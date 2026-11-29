import Mathlib.RingTheory.PowerSeries.Log

/-!
# Hanna's logarithmic-reversion conjectures C1 and C2

Source: https://oeis.org/A294115 and https://oeis.org/A293379
The conjectures were proposed by Paul D. Hanna in 2017.
Formalization: @NOELOO6.

Write l = sum L(n) x^n/n! for the compositional inverse of log G.
Multiplication of coefficient n by (n-1)! gives L(n)/n for n>0.
The transform exponentiates that series. The first assertion states
existence and uniqueness of the two-sided reversion and integrality
of every transformed coefficient. For G=1+xG^m the next two assertions
express the proposed rational function by cross-multiplication. One uses
ordinary powers for integral m. The other allows any rational m through
the usual definition G^m=exp(m log G).
-/

namespace OMA.S_oeis_a294115
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev S := ℚ⟦X⟧
abbrev ZS := ℤ⟦X⟧
def liftZ : ZS →+* S := map (Int.castRingHom ℚ)
def weight (f : S) : S := mk fun n => if n=0 then 0 else ((n-1).factorial:ℚ)*coeff n f
def transform (f : S) : S := (exp ℚ).subst (weight f)
def linear (j : ℚ) : S := 1-C j*X
def IsReverse (f l : S) : Prop := constantCoeff l=0 ∧ f.subst l=X ∧ l.subst f=X
def FussEquation (m : ℤ) (g : S) : Prop := (g-1)*g^(-m).toNat=X*g^m.toNat
def rationalPower (g : S) (m : ℚ) : S := (exp ℚ).subst (C m*logOf g)

theorem main :
    (∀ g : ZS,constantCoeff g=1 → coeff 1 g=1 →
      ∃ l : S,IsReverse (logOf (liftZ g)) l ∧ (∃ z : ZS,liftZ z=transform l) ∧
        ∀ b : S,IsReverse (logOf (liftZ g)) b → b=l) ∧
    (∀ (m : ℤ) (g l : S),constantCoeff g=1 → FussEquation m g →
      IsReverse (logOf g) l → transform l*linear (1-(m:ℚ))=linear (-(m:ℚ))) ∧
    (∀ (m : ℚ) (g l : S),constantCoeff g=1 → g=1+X*rationalPower g m →
      IsReverse (logOf g) l → transform l*linear (1-m)=linear (-m)) := by
  sorry

end
end OMA.S_oeis_a294115
