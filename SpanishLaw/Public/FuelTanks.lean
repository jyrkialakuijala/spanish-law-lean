import SpanishLaw.Core.Days
import SpanishLaw.Core.Months
import SpanishLaw.Core.OpenTexture

/-!
# Petrol stations: old single-wall tanks, sale in cans

Real Decreto 706/2017, which approves the technical instruction MI-IP 04. The instruction itself (distances, inspection terms) is not in the texts of this project; only the provisions of the decree are modelled. It entered into force on 2 November 2017, from where the terms run. Volumes are litres.

COVERS RD:2017:706 da-3, dt-2, dt-3, dt-5, df-4
LEFT OUT RD:2017:706 unico, da-1, da-2, da-4, da-5, dt-1, dt-4, df-1, df-2, df-3: approval, military installations, papers, inspection by the instruction
LEFT OUT RD:2017:706 dt-2: tightness tests and leak detection in detail
-/

namespace SpanishLaw.Public.FuelTanks

open SpanishLaw.Core

/-- [RD:2017:706 art. df-4] «entrará en vigor a los tres meses de su publicación» -/
def inForce : Date := ⟨2017, 11, 2⟩

/-- Years given to change the tanks, by age of the installation (from its authorisation or entry in the register, or from the lining of the tank).
    [RD:2017:706 art. dt-2] «Instalaciones con más de cuarenta años: Tres años.» «Instalaciones con más de treinta años: Cinco años.» «Instalaciones con más de veinte años: Siete años.» «Para el resto de instalaciones: Nueve años.» «La fecha de antigüedad será la de la autorización de funcionamiento de la instalación o la fecha de registro de la instalación»
    The day on which the age is taken is not stated; here the day of entry into force, from which the terms run. -/
def adaptBy (authorised : Date) : Date :=
  let older (n : Nat) : Bool := decide (civilExpiry authorised (.years n) < inForce)
  civilExpiry inForce (.years (if older 40 then 3 else if older 30 then 5 else if older 20 then 7 else 9))

/-- The last of the terms ended on 2 November 2026. -/
theorem terms_have_ended : adaptBy ⟨1970, 1, 1⟩ = ⟨2020, 11, 2⟩ ∧ adaptBy ⟨1980, 1, 1⟩ = ⟨2022, 11, 2⟩ ∧ adaptBy ⟨1990, 1, 1⟩ = ⟨2024, 11, 2⟩ ∧ adaptBy ⟨2010, 1, 1⟩ = ⟨2026, 11, 2⟩ := by decide

structure BuriedInstallation where
  /-- Tanks and pressure pipes both. -/
  doubleWall : Bool
  /-- Supplies vehicles that do not belong to its holder, or the keeper of the product changes. -/
  suppliesOthers : Bool
  /-- Sales of the two calendar years before the year of the term (later: of each second year). -/
  salesYearBefore : Nat
  salesTwoYearsBefore : Nat
  /-- Tightness certified by a control body with the empty tank, and a leak detection system put in. -/
  testedAndMonitored : Bool
  deriving DecidableEq, Repr

inductive TankDuty where | nothing | testAndMonitor | doubleWall deriving DecidableEq, Repr

/-- What must have been done at the end of the term (`adaptBy`), for a buried installation that existed in November 2017 and has tanks or pressure pipes of a single wall; before that day nothing is owed yet. Reading adopted: from 2040 also those who supply only their own vehicles need the double wall, because the text then speaks of all single-wall installations.
    [RD:2017:706 art. dt-2] «con un volumen total de ventas anual superior a 3.000.000 litros deberán disponer de tanques de doble pared y tuberías de impulsión de doble pared» «como media aritmética de los dos años naturales anteriores al que le corresponda adaptarse» «Este mismo cálculo se realizará obligatoriamente cada dos años» «no será necesaria la sustitución por tuberías de impulsión de doble pared ni por tanque de doble pared o, en su defecto, transformarlo en doble pared, siempre y cuando» «En todo caso esta exención será de aplicación hasta el 1 de enero de 2040» -/
def BuriedInstallation.duty (i : BuriedInstallation) (adaptationEnds today : Date) : TankDuty :=
  if i.doubleWall || today ≤ adaptationEnds then .nothing
  else if ⟨2040, 1, 1⟩ ≤ today then .doubleWall
  else if i.suppliesOthers && 6000000 < i.salesYearBefore + i.salesTwoYearsBefore then .doubleWall
  else if i.testedAndMonitored then .nothing else .testAndMonitor

/-- Exactly three million litres a year on the mean still leaves the cheaper way; a good year alone does not decide. -/
theorem mean_of_two_years :
    let i : BuriedInstallation := ⟨false, true, 3500000, 2500000, true⟩
    let e := adaptBy ⟨2010, 1, 1⟩
    i.duty e ⟨2027, 1, 1⟩ = .nothing ∧ { i with salesYearBefore := 3500001 }.duty e ⟨2027, 1, 1⟩ = .doubleWall ∧
    { i with salesYearBefore := 3500001 }.duty e ⟨2026, 11, 2⟩ = .nothing ∧ i.duty e ⟨2040, 1, 1⟩ = .doubleWall := by decide

theorem from_2040_all (i : BuriedInstallation) (h : i.doubleWall = false) (e d : Date) (he : ¬ d ≤ e) (hd : (⟨2040, 1, 1⟩ : Date) ≤ d) : i.duty e d = .doubleWall := by
  simp [BuriedInstallation.duty, h, he, hd]

/-- Pipes that suck: three years to move the check valve to the pump; unattended stations: twelve months to adapt. [RD:2017:706 art. dt-3] «de tres años para la instalación de la válvula de retención antirretorno a la entrada del surtidor» [RD:2017:706 art. dt-5] «en un plazo no superior a doce meses» -/
def valveBy : Date := civilExpiry inForce (.years 3)
def unattendedBy : Date := civilExpiry inForce (.months 12)

/-- Sale in cans at the pump: 60 litres of petrol, 240 of diesel at most, filled from the nozzle; no store of filled cans. [RD:2017:706 art. da-3] «El suministro será como máximo de 60 litros para gasolina y 240 litros para gasóleo» «exclusivamente desde el boquerel de un aparato surtidor de la instalación» «Se prohíbe el almacenamiento de gasolinas y gasóleos envasados en las instalaciones de venta al público.» -/
def mayFillCans (diesel : Bool) (litres : Nat) (fromNozzle : Bool) : Bool := fromNozzle && decide (litres ≤ if diesel then 240 else 60)

theorem petrol_can : mayFillCans false 60 true = true ∧ mayFillCans false 61 true = false ∧ mayFillCans true 61 true = true := by decide

/-- Stations open to the public that sell three or more kinds of petrol and diesel must have water and air. [RD:2017:706 art. da-3] «que distribuyan tres o más productos diferentes de gasolinas y gasóleos de automoción, deberán disponer de los aparatos necesarios para el suministro de agua y aire» -/
def needsWaterAndAir (products : Nat) : Bool := decide (3 ≤ products)

end SpanishLaw.Public.FuelTanks
