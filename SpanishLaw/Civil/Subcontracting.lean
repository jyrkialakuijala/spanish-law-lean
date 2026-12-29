import SpanishLaw.Core.Terms

/-!
# Chains of subcontractors in construction

Ley 32/2006: how deep a chain of subcontractors on a construction site may be, who may pass work on, what a firm must have, who answers for wages when the rules are broken.

COVERS L:2006:32 2-5, 7, 8
LEFT OUT L:2006:32 3: the other definitions
LEFT OUT L:2006:32 2: list of the works of construction
LEFT OUT L:2006:32 4: organization of its own and training, which are facts to be proved
LEFT OUT L:2006:32 7: illegal supply of workers under the Workers' Statute
LEFT OUT L:2006:32 8: contents and access of the book
LEFT OUT L:2006:32 dt-1: artt. 4 and 5 do not hold for works begun before 19 April 2007
-/

namespace SpanishLaw.Civil.Subcontracting

open SpanishLaw.Core

/-- Someone who works on the site. -/
inductive Post where
  /-- The *contratista*, who contracted with the developer. -/
  | contractor
  /-- Subcontractor of level 1, 2, 3… -/
  | subcontractor (level : Nat)
  /-- A self-employed person working alone. [L:2006:32 art. 3] «Cuando el trabajador autónomo emplee en la obra a trabajadores por cuenta ajena, tendrá la consideración de contratista o subcontratista a los
      efectos de la presente Ley.» -/
  | selfEmployed
  deriving DecidableEq, Repr

/-- Whether he may pass on work in the ordinary regime; `handToolsOnly`: his firm brings essentially labour, with no equipment of its own but hand tools.
    [L:2006:32 art. 5] «La subcontratación, como forma de organización productiva, no podrá ser limitada, salvo en las condiciones y en los supuestos previstos en esta Ley.» «b) El contratista podrá contratar con las empresas subcontratistas o trabajadores autónomos la ejecución de los trabajos que hubiera contratado con el promotor. c) El primer y segundo subcontratistas
    podrán subcontratar la ejecución de los trabajos que, respectivamente, tengan contratados, salvo en los supuestos previstos en la letra f) del presente apartado. d) El tercer subcontratista no
    podrá subcontratar los trabajos que hubiera contratado con otro subcontratista o trabajador autónomo. e) El trabajador autónomo no podrá subcontratar los trabajos a él encomendados ni a otras
    empresas subcontratistas ni a otros trabajadores autónomos. f) Asimismo, tampoco podrán subcontratar los subcontratistas, cuya organización productiva puesta en uso en la obra consista
    fundamentalmente en la aportación de mano de obra, entendiéndose por tal la que para la realización de la actividad contratada no utiliza más equipos de trabajo propios que las herramientas
    manuales, incluidas las motorizadas portátiles» -/
def mayPassOn (p : Post) (handToolsOnly : Bool) : Bool :=
  match p with
  | .contractor => true
  | .subcontractor n => decide (n ≤ 2) && !handToolsOnly
  | .selfEmployed => false

/-- Ground of the exceptional extra level. [L:2006:32 art. 5] «No obstante lo dispuesto en el apartado anterior, cuando en casos fortuitos debidamente justificados, por exigencias de especialización de los trabajos,
    complicaciones técnicas de la producción o circunstancias de fuerza mayor por las que puedan atravesar los agentes que intervienen en la obra, fuera necesario, a juicio de la dirección facultativa, la
    contratación de alguna parte de la obra con terceros, excepcionalmente se podrá extender la subcontratación establecida en el apartado anterior en un nivel adicional, siempre que se haga constar por la
    dirección facultativa su aprobación previa y la causa o causas motivadoras de la misma en el Libro de Subcontratación al que se refiere el artículo 7 de esta Ley.» -/
inductive ExtraGround where
  | specialization | technicalComplication | forceMajeure
  deriving DecidableEq, Repr

/-- Whether he may pass on work with a ground for one level more, approved before by the direction of the works and written in the book.
    [L:2006:32 art. 5] «No se aplicará la ampliación excepcional de la subcontratación prevista en el párrafo anterior en los supuestos contemplados en las letras e) y f) del apartado anterior, salvo que la circunstancia motivadora
    sea la de fuerza mayor.» -/
def mayPassOnExtra (p : Post) (handToolsOnly : Bool) (g : ExtraGround) (approvedInBook : Bool) : Bool :=
  mayPassOn p handToolsOnly || (approvedInBook &&
    match p with
    | .contractor => true
    | .subcontractor n => decide (n ≤ 3) && (!handToolsOnly || g == .forceMajeure)
    | .selfEmployed => g == .forceMajeure)

/-- The chain ends at the third link, and with every permission at the fourth. -/
theorem greatest_depth (n : Nat) (h : Bool) (g : ExtraGround) (b : Bool) :
    (mayPassOn (.subcontractor n) h = true → n ≤ 2) ∧ (mayPassOnExtra (.subcontractor n) h g b = true → n ≤ 3) := by
  constructor
  · intro k; simp [mayPassOn] at k; exact k.1
  · intro k
    simp only [mayPassOnExtra, mayPassOn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
    rcases k with k | k
    · omega
    · exact k.2.1

/-- Special skill helps the third subcontractor, but not a labour-only firm of the first level: that one needs force majeure. -/
theorem labour_only_firms_stay_last :
    mayPassOnExtra (.subcontractor 3) false .specialization true = true ∧ mayPassOnExtra (.subcontractor 1) true .specialization true = false ∧
    mayPassOnExtra (.subcontractor 1) true .forceMajeure true = true := by decide

/-- Where the act itself keeps its book of subcontractors. [L:2006:32 art. 8] «En toda obra de construcción, incluida en el ámbito de aplicación de esta Ley, cada contratista deberá disponer de un Libro de Subcontratación.» -/
def articleOfTheBook : Nat := 8

/-- The article to which art. 5.3 sends for the book. [L:2006:32 art. 5] «al que se refiere el artículo 7 de esta Ley» -/
def articleCitedForTheBook : Nat := 7

/-- FINDING: art. 5.3 sends to art. 7 for the *Libro de Subcontratación*, but art. 7 is on supervision and liability, and the book is in art. 8. The reference is off by one; nothing turns on it, since there is only one book. -/
theorem wrong_reference : articleCitedForTheBook + 1 = articleOfTheBook := rfl

/-- Last day for the contractor to report an extra level to the labour authority. [L:2006:32 art. 5] «mediante la remisión, en el plazo de los cinco días hábiles siguientes a su aprobación, de un informe» -/
def reportDeadline (p : Place) (approved : Date) : Date := adminDaysExpiry p approved 5

theorem report_example : reportDeadline .plain ⟨2026, 3, 5⟩ = ⟨2026, 3, 12⟩ := by decide

/-- Whether a firm that habitually works on contract in construction has enough permanent workers. The share rose in steps: since the month 37 of the act (19 April 2010) it is 30 %.
    [L:2006:32 art. 4] «Las empresas cuya actividad consista en ser contratadas o subcontratadas habitualmente para la realización de trabajos en obras del sector de la construcción deberán contar, en los términos que se determine
    reglamentariamente, con un número de trabajadores contratados con carácter indefinido que no será inferior al 10 por ciento durante los dieciocho primeros meses de vigencia de esta Ley, ni al 20 por ciento
    durante los meses del decimonoveno al trigésimo sexto, ni al 30 por ciento a partir del mes trigésimo séptimo, inclusive.» -/
def enoughPermanent (permanent all : Nat) : Bool := decide (all * 30 ≤ permanent * 100)

theorem permanent_example : enoughPermanent 3 10 = true ∧ enoughPermanent 3 11 = false := by decide

/-- A subcontract as the contractor finds it. -/
structure Subcontract where
  /-- The subcontractor is in the register of accredited firms (*Registro de Empresas Acreditadas*) and proved training and prevention. -/
  accredited : Bool
  /-- The work was passed on by one who was allowed to. -/
  chainLawful : Bool
  deriving DecidableEq, Repr

/-- Whether the subcontractor and the contractor answer together for wages and social security of the workers. The act does not say that a subcontract against its rules is void. It does not matter whether both have the same trade.
    [L:2006:32 art. 7] «Sin perjuicio de otras responsabilidades establecidas en la legislación social, el incumplimiento de las obligaciones de acreditación y registro exigidas en el artículo 4.2, o del régimen de subcontratación
    establecido en el artículo 5, determinará la responsabilidad solidaria del subcontratista que hubiera contratado incurriendo en dichos incumplimientos y del correspondiente contratista respecto de las
    obligaciones laborales y de Seguridad Social derivadas de la ejecución del contrato acordado que correspondan al subcontratista responsable del incumplimiento en el ámbito de ejecución de su contrato,
    cualquiera que fuera la actividad de dichas empresas.» -/
def Subcontract.jointLiability (s : Subcontract) : Bool := !s.accredited || !s.chainLawful

/-- One breach is enough, whichever it is. -/
theorem either_breach_is_enough (x : Bool) : (⟨false, x⟩ : Subcontract).jointLiability = true ∧ (⟨x, false⟩ : Subcontract).jointLiability = true := by
  cases x <;> decide

end SpanishLaw.Civil.Subcontracting
