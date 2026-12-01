import Mathlib

/-!
# Exact inversion of the third-axis rank deficit into interval endpoints

The arithmetic is fully general in B,c,s,k. It does not assume
that any Segre variety is nondefective and cannot solve the original
conjecture by itself. The original critical-format inputs are
B=(a-1)*(b-1), s=a+b-2, b≤c≤B.
-/
namespace OMA.FriedlandPlateau

/-- A quotient of two positive-dimensional critical-format
polynomials equals k exactly when c satisfies two polynomial
inequalities. This avoids sampling any finite range of c. -/
theorem quotient_eq_iff_inequalities
    (B c s k : ℕ)
    (hc : c ≤ B) (hk : k ≤ B) (hs : 0 < s) :
    ((B+1-c)*s)/(c+s)=k ↔
      s*(B-k) < (s+k+1)*c ∧
      (s+k)*c ≤ s*(B+1-k) := by
  have hp : 0 < c+s := by omega
  have hsumc : (B+1-c)+c=B+1 := by omega
  have hsumk : (B+1-k)+k=B+1 := by omega
  have hsumk' : (B-k)+(k+1)=B+1 := by omega
  have Hc : (B+1-c)*s+c*s=(B+1)*s := by
    calc
      (B+1-c)*s+c*s = ((B+1-c)+c)*s := by ring
      _ = (B+1)*s := congrArg (fun n : ℕ => n*s) hsumc
  have Hk : (B+1-k)*s+k*s=(B+1)*s := by
    calc
      (B+1-k)*s+k*s = ((B+1-k)+k)*s := by ring
      _ = (B+1)*s := congrArg (fun n : ℕ => n*s) hsumk
  have Hk' : (B-k)*s+(k+1)*s=(B+1)*s := by
    calc
      (B-k)*s+(k+1)*s = ((B-k)+(k+1))*s := by ring
      _ = (B+1)*s := congrArg (fun n : ℕ => n*s) hsumk'
  constructor
  · intro h
    have lo : k*(c+s) ≤ (B+1-c)*s :=
      (Nat.le_div_iff_mul_le hp).mp (by omega)
    have hi : (B+1-c)*s < (k+1)*(c+s) :=
      (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    constructor
    · nlinarith [Hc,Hk']
    · nlinarith [Hc,Hk]
  · rintro ⟨hlo,hhi⟩
    have lo : k*(c+s) ≤ (B+1-c)*s := by
      nlinarith [Hc,Hk]
    have hi : (B+1-c)*s < (k+1)*(c+s) := by
      nlinarith [Hc,Hk']
    have lk : k ≤ ((B+1-c)*s)/(c+s) :=
      (Nat.le_div_iff_mul_le hp).mpr lo
    have uk : ((B+1-c)*s)/(c+s) < k+1 :=
      (Nat.div_lt_iff_lt_mul hp).mpr hi
    omega

/-- Every exact deficit k occupies a consecutive interval of widths.
The two right-hand quotients are explicit closed forms for the
left and right endpoints; intervals may be empty. -/
theorem quotient_eq_iff_interval
    (B c s k : ℕ)
    (hc : c ≤ B) (hk : k ≤ B) (hs : 0 < s) :
    ((B+1-c)*s)/(c+s)=k ↔
      (s*(B-k))/(s+k+1) < c ∧
      c ≤ (s*(B+1-k))/(s+k) := by
  rw [quotient_eq_iff_inequalities B c s k hc hk hs]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < s+k+1)).mpr hlo
    · have hc' : c*(s+k) ≤ s*(B+1-k) := by
        simpa only [Nat.mul_comm c (s+k)] using hhi
      exact (Nat.le_div_iff_mul_le (by omega : 0 < s+k)).mpr hc'
  · rintro ⟨hlo,hhi⟩
    constructor
    · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < s+k+1)).mp hlo
    · have hc' : c*(s+k) ≤ s*(B+1-k) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < s+k)).mp hhi
      simpa only [Nat.mul_comm c (s+k)] using hc'

#print axioms quotient_eq_iff_inequalities
#print axioms quotient_eq_iff_interval

end OMA.FriedlandPlateau
