import OMAReductions.R_oeis_a380974_R1


namespace PronicDigits
def rep : ℕ → ℕ
  | 0 => 0
  | n+1 => 10 * rep n + 1

theorem ten_pow (n : ℕ) : 10^n = 9*rep n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, rep]; ring

theorem block (n d : ℕ) : Nat.ofDigits 10 (List.replicate n d) = d * rep n := by
  induction n with
  | zero => simp [rep, Nat.ofDigits]
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih, rep]; ring

def fits (k : ℕ) := (Nat.digits 10 (k*(k-1))).toFinset.card = 2

private theorem digits_end (w : List ℕ) (e : ℕ) (h : e ≠ 0)
    (hb : ∀ d ∈ w ++ [e], d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (w ++ [e])) = w ++ [e] := by
  apply Nat.digits_ofDigits _ (by decide) _ hb
  intro _
  simpa using h

private theorem step (k : ℕ) (w : List ℕ) (e : ℕ) (h : e ≠ 0)
    (hb : ∀ d ∈ w ++ [e], d < 10)
    (hv : k*(k-1)=Nat.ofDigits 10 (w ++ [e]))
    (hc : (w ++ [e]).toFinset.card=2) : fits k := by
  unfold fits
  rw [hv,digits_end w e h hb,hc]

private theorem rep_set (n d : ℕ) : (List.replicate (n+1) d).toFinset = {d} := by
  ext x
  simp [List.mem_replicate]

theorem families (k : ℕ) : let t := 10^(3+k)
    fits ((t+2)/6) ∧ fits ((t+2)/3) ∧ fits ((2*t+1)/3) ∧ fits t ∧ fits (t+1) := by
  dsimp only
  let m := k+2
  let r := rep m
  have e : 10^(3+k) = 90*r+10 := by
    rw [show 3+k=m+1 by omega,pow_succ,ten_pow]
    dsimp only [r]; ring
  have hrep : rep (m+1) = 10*r+1 := rfl
  have hten : 10^m = 9*r+1 := ten_pow _
  have hsucc : 10^(m+1) = 90*r+10 := by rw [pow_succ,hten];ring
  rw [e]
  have h1 : (90*r+10+2)/6 = 15*r+2 := by omega
  have h2 : (90*r+10+2)/3 = 30*r+4 := by omega
  have h3 : (2*(90*r+10)+1)/3 = 60*r+7 := by omega
  rw [h1,h2,h3]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply step _ (List.replicate m 2 ++ List.replicate m 7) 2 (by decide)
    · simp [List.mem_replicate]
    · simp only [Nat.ofDigits_append,List.length_append,List.length_replicate,block,
        Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,hten]
      change (15*r+2)*(15*r+2-1) = _
      rw [show 15*r+2-1 = 15*r+1 by omega]
      change _ = 2*r+(9*r+1)*(7*r)+(9*r+1)*(9*r+1)*(2+10*0)
      ring
    · simp [m,rep_set]
  · apply step _ (List.replicate (m+1) 2 ++ List.replicate m 1) 1 (by decide)
    · simp [List.mem_replicate]
    · simp only [Nat.ofDigits_append,List.length_append,List.length_replicate,block,
        Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_one,hten,hrep]
      rw [show 30*r+4-1=30*r+3 by omega]
      dsimp only [r]; ring
    · simp [m,rep_set]
  · apply step _ (List.replicate (m+1) 2 ++ List.replicate m 4) 4 (by decide)
    · simp [List.mem_replicate]
    · simp only [Nat.ofDigits_append,List.length_append,List.length_replicate,block,
        Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_one,hten,hrep]
      rw [show 60*r+7-1=60*r+6 by omega]
      dsimp only [r]; ring
    · simp [m,rep_set]
  · apply step _ (List.replicate (m+1) 0 ++ List.replicate m 9) 9 (by decide)
    · simp [List.mem_replicate]
    · simp only [Nat.ofDigits_append,List.length_append,List.length_replicate,block,
        Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_one,hten,hrep]
      rw [show 90*r+10-1=90*r+9 by omega]
      dsimp only [r]; ring
    · simp [m,rep_set]
  · apply step _ (List.replicate (m+1) 0 ++ [1] ++ List.replicate m 0) 1 (by decide)
    · simp [List.mem_replicate]
    · simp only [Nat.ofDigits_append,List.length_append,List.length_replicate,List.length_singleton,block,
        Nat.ofDigits_cons,Nat.ofDigits_nil,pow_add,pow_one,hten,hrep]
      rw [show 90*r+10+1-1=90*r+10 by omega]
      dsimp only [r]; ring
    · simp [m,rep_set]
end PronicDigits

theorem OMA.solution : OMA.R_oeis_a380974_R1.H1 := PronicDigits.families
