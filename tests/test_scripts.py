"""Tests of the scripts that need neither the network nor the cache: python3 -m unittest discover tests"""
import contextlib
import io
import sys
import tempfile
import unittest
import urllib.error
import xml.etree.ElementTree as ET
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import audit  # noqa: E402
import boe  # noqa: E402
import catalogue  # noqa: E402
import check_agreements  # noqa: E402
import check_quotes  # noqa: E402
import citations  # noqa: E402
import fetch_catalogue  # noqa: E402
from rng import Rng  # noqa: E402


def version(norm, published, start, text):
    return f'<version id_norma="{norm}" fecha_publicacion="{published}" fecha_vigencia="{start}"><p class="articulo">Artículo 1.</p><p>{text}</p></version>'


def act(*versions):
    return ET.fromstring('<r><texto><bloque id="a1" tipo="precepto" titulo="Artículo 1">' + "".join(versions) + "</bloque></texto></r>")


class Versions(unittest.TestCase):
    def text(self, a, day):
        return [x.text for x in boe.articles(a, day)]

    def test_an_amendment_undone_before_it_began_is_not_served(self):
        a = act(version("A", "20151031", "20160102", "old"), version("B", "20231220", "20240601", "dead"),
                version("C", "20240112", "20240112", "old again"), version("D", "20240522", "20240523", "new"))
        self.assertIn("new", self.text(a, "2026-12-29")[0])
        self.assertIn("old again", self.text(a, "2024-02-01")[0])

    def test_a_version_that_has_not_begun_is_announced_only(self):
        a = act(version("A", "20200101", "20200101", "now"), version("B", "20261201", "20270101", "later"))
        self.assertIn("now", self.text(a, "2026-12-29")[0])
        self.assertEqual(boe.articles(a, "2026-12-29")[0].next, "2027-01-01")

    def test_a_block_repealed_as_a_whole_is_gone_after_its_last_day(self):
        block = '<r><texto><bloque tipo="precepto" titulo="Artículo 1" fecha_caducidad="20140328"><version fecha_vigencia="19960206"><p>x</p></version></bloque></texto></r>'
        act = ET.fromstring(block)
        self.assertTrue(boe.articles(act, "2014-03-29")[0].gone)
        self.assertFalse(boe.articles(act, "2014-03-28")[0].gone)
        self.assertEqual(boe.articles(act, "2014-03-28")[0].next, "2014-03-29")

    def test_labels(self):
        for title, label in (("Artículo 20 bis", "20-bis"), ("Artículo 1.255", "1255"), ("Artículo único", "unico")):
            self.assertEqual(boe.label(title, ""), label)


class Titles(unittest.TestCase):
    def test_kinds(self):
        for title, kind in (("Ley Orgánica 3/2018, de 5 de diciembre", "Ley Orgánica"), ("Real Decreto-ley 6/2023, de 19 de diciembre", "Real Decreto-ley"),
                            ("Real Decreto Legislativo 1/2010", "Real Decreto Legislativo"), ("Decreto-ley 5/1965", "Decreto-ley"),
                            ("Corrección de errores de la Ley 3/2018", None), ("Plan de Desarrollo (Continuación)", None),
                            ("Instrumento de Ratificación del Convenio", "Acuerdo Internacional")):
            self.assertEqual(catalogue.kind_of(title), kind)

    def test_number_and_date(self):
        f = catalogue.number_and_date
        self.assertEqual(f("Ley 35/2006, de 28 de noviembre, del Impuesto", "20061129"), (35, "20061128", True))
        self.assertEqual(f("Decreto 3269/1969, 26 de diciembre, por el que", "19700105"), (3269, "19691226", True))
        self.assertEqual(f("Orden de 4 de julio de 1961 por la que", "19610712"), (0, "19610704", True))
        self.assertEqual(f("Orden ECO/734/2004, de 11 de marzo, sobre", "20040324"), (734, "20040311", True))
        self.assertEqual(f("Orden por la que se suprime la Comisión", "19691022"), (0, "19691022", False))
        self.assertEqual(f("Ley 9/1970, de 31 de abril, imposible", "19700501")[2], False)


class Citations(unittest.TestCase):
    def cite(self, text):
        return [(c["kind"], c["number"], c["year"]) for c in citations.found(text)]

    def test_kinds_are_kept_apart(self):
        self.assertEqual(self.cite("Real Decreto-ley 3/2012, de 10 de febrero, y Ley 35/2006, de 28 de noviembre"),
                         [("Real Decreto-ley", 3, 2012), ("Ley", 35, 2006)])
        self.assertEqual(self.cite("el Real Decreto Legislativo 1/2010, de 2 de julio"), [("Real Decreto Legislativo", 1, 2010)])

    def test_a_citation_without_day_is_not_read(self):
        self.assertEqual(self.cite("la Ley 35/2006 y la Ley 4/2020 de noviembre"), [])


class Summaries(unittest.TestCase):
    def test_a_day_that_the_server_cannot_give_is_recorded(self):
        error = urllib.error.HTTPError("u", 500, "x", None, None)
        with mock.patch.object(fetch_catalogue, "request", side_effect=error), mock.patch.object(fetch_catalogue, "FAILED", []), \
                mock.patch.object(fetch_catalogue, "day_from_page", side_effect=OSError), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(fetch_catalogue.day(__import__("datetime").date(1970, 1, 2)), [])
            self.assertEqual(fetch_catalogue.FAILED, ["19700102"])

    def test_the_page_of_an_issue(self):
        page = ('<h3 id="sec71">I. Disposiciones generales</h3><h4>MINISTERIO A</h4><h5>x</h5><li class="dispo"><p>Orden de <b>1</b> de enero</p><ul>id=BOE-A-1994-1"</ul>'
                '<h3 id="sec72A">II. Autoridades y personal. - A. Nombramientos</h3><h4>B &amp; C</h4><li class="dispo"><p>Nombramiento</p><ul>BOE-A-1994-2</ul>'
                '<h3 id="sec75A">V. Anuncios. - A. Contratación</h3><li class="dispo"><p>Anuncio</p><ul>BOE-B-1994-3</ul>')
        rows = fetch_catalogue.page_items(__import__("datetime").date(1994, 1, 8), page)
        self.assertEqual([(r["section"], r["department"], r["id"], r["title"]) for r in rows],
                         [("1", "MINISTERIO A", "BOE-A-1994-1", "Orden de 1 de enero"), ("2A", "B & C", "BOE-A-1994-2", "Nombramiento")])

    def test_a_refusal_stops_the_program(self):
        error = urllib.error.HTTPError("u", 403, "x", None, None)
        with mock.patch.object(fetch_catalogue, "request", side_effect=error), self.assertRaises(urllib.error.HTTPError):
            fetch_catalogue.day(__import__("datetime").date(1970, 1, 2))


class Generator(unittest.TestCase):
    def test_xoshiro_reference(self):
        # First outputs of xoshiro256** by Blackman and Vigna for the state 1, 2, 3, 4.
        r = Rng(0)
        r.state = [1, 2, 3, 4]
        self.assertEqual([r.next() for _ in range(4)], [11520, 0, 1509978240, 1215971899390074240])

    def test_splitmix_reference(self):
        self.assertEqual(Rng(0).state[0], 0xE220A8397B1DCDAF)


class Scores(unittest.TestCase):
    def test_tally(self):
        rows = [{"label": "legal", "v": "legal"}, {"label": "legal", "v": "illegal"}, {"label": "illegal", "v": "not_covered"}]
        self.assertEqual(check_agreements.tally(rows, "v"), "1 right, 1 wrong, 1 not covered")

    def test_join_wants_every_document(self):
        with tempfile.TemporaryDirectory() as d:
            check_agreements.write(Path(d) / "documents.jsonl", [{"id": "A001"}])
            check_agreements.write(Path(d) / "p.jsonl", [])
            with self.assertRaises(AssertionError):
                check_agreements.join(Path(d), [Path(d) / "p.jsonl"])


class Quotes(unittest.TestCase):
    def test_tags(self):
        self.assertEqual(check_quotes.TAG.search("[L:2006:35@2025-12-31 art. 23, da-1]").groups(), ("L:2006:35@2025-12-31", "23, da-1"))
        self.assertEqual(check_quotes.dated("L:2006:35@2025-12-31"), ("L:2006:35", "2025-12-31"))
        self.assertEqual(check_quotes.dated("CC"), ("CC", boe.TODAY))

    def test_an_article_whose_next_wording_has_begun_cannot_be_quoted(self):
        self.assertEqual(check_quotes.usable(False, "2026-01-01", "x", "2026-02-01"), "NOT IN FORCE")
        self.assertEqual(check_quotes.usable(False, "2026-01-01", "x", "2025-12-31"), "x")


class Audit(unittest.TestCase):
    def test_comments_and_strings_do_not_count(self):
        self.assertFalse(audit.FORBIDDEN.search(audit.code_only('/- sorry /- axiom -/ -/ def s := "sorry" -- admit')))
        self.assertTrue(audit.FORBIDDEN.search(audit.code_only("theorem x : p := by sorry")))


if __name__ == "__main__":
    unittest.main()
