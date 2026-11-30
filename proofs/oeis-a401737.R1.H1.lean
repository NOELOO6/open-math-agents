import OMAReductions.R_oeis_a401737_R1
/-!
# Explicit infinite progressions for the diagonal of the greedy square coloring

The array and conjecture are due to Alper Ferudun. The finite-window propagation,
packed mex certificate and its verification adapt @masmt555's LeftToSolve PR
128309. @DevinWatson established the basic greedy symmetry and diagonal witness
lemmas in PR 117273. Here the new simultaneous diagonal/row matching test
turns certified row phases into infinite lower bounds on the diagonal itself.
-/
namespace OMA.R_oeis_a401737_R1.Certificate
open OMA.S_oeis_a401737

private def IsT (T : ℕ → ℕ → ℕ) : Prop := ∀ x y, T x y = sInf {c : ℕ | ¬∃ d : ℕ, 1≤d ∧ d ≤ min x y ∧ T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c}

private theorem as_mex {T : ℕ → ℕ → ℕ} (h : Good T) : IsT T := by
  intro x y
  have e := (h x y).csInf_eq
  simpa only [le_min_iff,and_assoc] using e.symm

private lemma eq_column_from_windows {T : ℕ → ℕ → ℕ} (ht : IsT T) {y a b : ℕ}
    (ha : y≤a) (hb : y≤b) (h :
      ∀ d, 1≤d → d≤y → ∀ z≤y, T (a-d) z=T (b-d) z) :
    ∀ z≤y, T a z=T b z := by
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz
    rw [ht a z,ht b z]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    apply not_congr
    constructor <;> rintro ⟨d,hd,hm,e,f,g⟩
    · have dz : d≤z := le_trans hm (min_le_right _ _)
      have H := h d hd (by omega) z hz
      have H' := h d hd (by omega) (z-d) (by omega)
      have H'' := ih (z-d) (by omega) (by omega)
      exact ⟨d,hd,le_min (by omega) dz,H ▸ e,H'' ▸ f,H' ▸ g⟩
    · have dz : d≤z := le_trans hm (min_le_right _ _)
      have H := h d hd (by omega) z hz
      have H' := h d hd (by omega) (z-d) (by omega)
      have H'' := ih (z-d) (by omega) (by omega)
      exact ⟨d,hd,le_min (by omega) dz,H.symm ▸ e,H''.symm ▸ f,H'.symm ▸ g⟩

/-- Equal sliding windows determine the entire future of a finite strip. -/
private lemma equal_future {T : ℕ → ℕ → ℕ} (ht : IsT T) {y a b : ℕ}
    (start : ∀ t<y, ∀ z≤y, T (a+t) z = T (b+t) z) :
    ∀ t, ∀ z≤y, T (a+t) z=T (b+t) z := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t<y
    · exact start t small
    · apply eq_column_from_windows ht (by omega) (by omega)
      intro d hd hd' z hz
      have eq := ih (t-d) (by omega) z hz
      convert eq using 2 <;> omega

private theorem agrees_with_table {T : ℕ → ℕ → ℕ} (ht : IsT T) (A : ℕ → ℕ → ℕ) (M N : ℕ)
    (check : ∀ x<M, ∀ y<N,
      (∀ c<A x y, ∃ d, 0<d ∧ d ≤ min x y ∧ A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c) ∧
      (∀ d, 0<d → d ≤ min x y →
        ¬(A (x-d) y=A x y ∧ A x (y-d)=A x y ∧ A (x-d) (y-d)=A x y))) :
    ∀ x<M, ∀ y<N, T x y=A x y := by
  intro x hx y hy
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨low,ok⟩ := check x hx y hy
    have prev (d : ℕ) (hd : 0<d) (hm : d ≤ min x y) :
        T (x-d) y=A (x-d) y ∧ T x (y-d)=A x (y-d) ∧ T (x-d) (y-d)=A (x-d) (y-d) := by
      have := hm.trans (min_le_left _ _)
      have := hm.trans (min_le_right _ _)
      exact ⟨ih _ (by omega) _ (by omega) _ hy rfl,ih _ (by omega) _ hx _ (by omega) rfl,
        ih _ (by omega) _ (by omega) _ (by omega) rfl⟩
    apply le_antisymm
    · rw [ht x y]
      apply Nat.sInf_le
      rintro ⟨d,hd,hm,a,b,c⟩
      obtain ⟨p,q,r⟩ := prev d hd hm
      exact ok d hd hm ⟨p ▸ a,q ▸ b,r ▸ c⟩
    · by_contra! H
      obtain ⟨d,hd,hm,p,q,r⟩ := low _ H
      have legal : T x y ∈ {c : ℕ | ¬∃ j : ℕ, 1 ≤ j ∧ j ≤ min x y ∧
          T (x-j) y=c ∧ T x (y-j)=c ∧ T (x-j) (y-j)=c} := by
        rw [ht x y]
        apply Nat.sInf_mem
        refine ⟨(Finset.range (x+1)).sup (fun j => T (x-j) y)+1,?_⟩
        rintro ⟨j,hj,hm,e,_,_⟩
        have le := Finset.le_sup (f:=fun j => T (x-j) y)
          (Finset.mem_range.mpr (show j<x+1 by omega))
        omega
      obtain ⟨p₁,p₂,p₃⟩ := prev d hd hm
      exact legal ⟨d,hd,hm,p₁.trans p,p₂.trans q,p₃.trans r⟩

private lemma mask_bit (L : List ℕ) (s i : ℕ) :
    (L.foldl (· ||| ·) s).testBit i=true ↔ s.testBit i=true ∨ ∃ v∈L, v.testBit i=true := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons,ih]
    simp [Nat.testBit_or,or_assoc]

private lemma mask_iff (A : ℕ → ℕ → ℕ) (x y c : ℕ) :
    (((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := A (x-d) y
    if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0).testBit c=true ↔ ∃ d, 0<d ∧ d ≤ min x y ∧
      A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c := by
  rw [mask_bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨v,⟨i,hi,rfl⟩,hb⟩
    split at hb
    · rename_i ok
      rw [Nat.testBit_two_pow] at hb
      have hv := of_decide_eq_true hb
      exact ⟨i+1,by omega,by omega,hv,ok.1.trans hv,ok.2.trans hv⟩
    · simp at hb
  · rintro ⟨d,hd,hm,e,f,g⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine ⟨2^c,⟨i,by omega,?_⟩,Nat.testBit_two_pow_self⟩
    simp [e,f,g]

private lemma mask_cert (A : ℕ → ℕ → ℕ) (x y : ℕ) (H : let m := ((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := A (x-d) y
    if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0
      (!m.testBit (A x y) && (List.range (A x y)).all (fun i => m.testBit i))=true) :
      (∀ c<A x y, ∃ d, 0<d ∧ d ≤ min x y ∧ A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c) ∧
      (∀ d, 0<d → d ≤ min x y →
        ¬(A (x-d) y=A x y ∧ A x (y-d)=A x y ∧ A (x-d) (y-d)=A x y)) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range] at H
  exact ⟨fun c hc => (mask_iff A x y c).mp (H.2 c hc),
    fun d hd hm bad => by
      have hit := (mask_iff A x y _).mpr ⟨d,hd,hm,bad⟩
      simp_all⟩


private def packed : Array ℕ := #[
    0x0,
    0x208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208,
    0x240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240,
    0x448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448,
    0x289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000,
    0x208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208,
    0x2404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d2240,
    0x448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448,
    0x28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a289000000,
    0x49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a491208208,
    0x4d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d2240240,
    0x69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b691448448,
    0x6522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90004dc652289000,
    0x6994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e3699491208,
    0x4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d2240,
    0x6916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488da899691448,
    0x28a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a289000000000000,
    0x2082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db692491208208208208,
    0x2402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d2240240240240,
    0x44844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b691448448448448,
    0x2c90006926516946522c90002c90006926516946522c90002c90004da8596946522890002c90006d24514dc6522c90002890004da8596dc652289000289000,
    0x2084912084db6d37236916912084912084db6d372369169120849120851b6d37236916912084912084db6d372369169120849120851b6d3723691691208491208,
    0x2404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d2240,
    0x4486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6996914486914488e46e491b6916914486914488e46e491b699691448691448,
    0x2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004938e28596522ca2890000005138e285965a28a289000000,
    0x49120820872b8ec9136d949a49120820872b8ec9136d949a491208208ae3ae47138d949a4912082087238ec8d36d949a4912082086e38ec8d34d949a491208208,
    0x4d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b2c72171a4d14d224024076491c72171a4d14d2240240b2491b71991a4d14d2240240,
    0x69144844892cb238dc8d169b69144844892cb238dc8d169c6914484488ecb238dc8d169b69144844892cb238dc8d169b69144844892db246dc8d169b691448448,
    0x6522c90009659637126526946522c90009659637126526948522c900092571b71a6526948522c900055b96371a4524dc8522c90004e6b1b89a6524dc652289000,
    0x699691208535b2a8e34a14e2699691208535b2a8e34a14e269969120852d9128e34a16e269969120852d9224e34a14e2699691208b74b228db6a14e2699491208,
    0x4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa95c95b51271c4d24d3240baa75c95a71271a4d24d3240bab91c76351271a4d24d2240]
private def grid (x y : ℕ) : ℕ := (packed[y]! >>> (3*x))%8
private def checkMask (A : ℕ → ℕ → ℕ) (x y : ℕ) : Bool :=
    let m := ((List.range (min x y)).map (fun i =>
        let d := i+1
        let c := A (x-d) y
        if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0
    !m.testBit (A x y) && (List.range (A x y)).all (fun i => m.testBit i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert0 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (0+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert8 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (8+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert16 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (16+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert24 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (24+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert32 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (32+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert40 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (40+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert48 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (48+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert56 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (56+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert64 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (64+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert72 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (72+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert80 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (80+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert88 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (88+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert96 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (96+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert104 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (104+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert112 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (112+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert120 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (120+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert128 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (128+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert136 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (136+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert144 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (144+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert152 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (152+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert160 : (List.range 8).all (fun j => (List.range 31).all (fun y => checkMask grid (160+j) y))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert168 : (List.range 4).all (fun j => (List.range 31).all (fun y => checkMask grid (168+j) y))=true := by decide +kernel

private theorem table_correct {T : ℕ → ℕ → ℕ} (ht : IsT T) : ∀ x<172, ∀ y<31, T x y=grid x y := by
  apply agrees_with_table ht
  intro x hx y hy
  apply mask_cert
  change checkMask grid x y=true
  by_cases h0 : x<8
  · have e := (List.all_eq_true.mp cert0) (x-0) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 0+(x-0)=x by omega] using he
  by_cases h8 : x<16
  · have e := (List.all_eq_true.mp cert8) (x-8) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 8+(x-8)=x by omega] using he
  by_cases h16 : x<24
  · have e := (List.all_eq_true.mp cert16) (x-16) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 16+(x-16)=x by omega] using he
  by_cases h24 : x<32
  · have e := (List.all_eq_true.mp cert24) (x-24) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 24+(x-24)=x by omega] using he
  by_cases h32 : x<40
  · have e := (List.all_eq_true.mp cert32) (x-32) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 32+(x-32)=x by omega] using he
  by_cases h40 : x<48
  · have e := (List.all_eq_true.mp cert40) (x-40) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 40+(x-40)=x by omega] using he
  by_cases h48 : x<56
  · have e := (List.all_eq_true.mp cert48) (x-48) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 48+(x-48)=x by omega] using he
  by_cases h56 : x<64
  · have e := (List.all_eq_true.mp cert56) (x-56) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 56+(x-56)=x by omega] using he
  by_cases h64 : x<72
  · have e := (List.all_eq_true.mp cert64) (x-64) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 64+(x-64)=x by omega] using he
  by_cases h72 : x<80
  · have e := (List.all_eq_true.mp cert72) (x-72) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 72+(x-72)=x by omega] using he
  by_cases h80 : x<88
  · have e := (List.all_eq_true.mp cert80) (x-80) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 80+(x-80)=x by omega] using he
  by_cases h88 : x<96
  · have e := (List.all_eq_true.mp cert88) (x-88) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 88+(x-88)=x by omega] using he
  by_cases h96 : x<104
  · have e := (List.all_eq_true.mp cert96) (x-96) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 96+(x-96)=x by omega] using he
  by_cases h104 : x<112
  · have e := (List.all_eq_true.mp cert104) (x-104) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 104+(x-104)=x by omega] using he
  by_cases h112 : x<120
  · have e := (List.all_eq_true.mp cert112) (x-112) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 112+(x-112)=x by omega] using he
  by_cases h120 : x<128
  · have e := (List.all_eq_true.mp cert120) (x-120) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 120+(x-120)=x by omega] using he
  by_cases h128 : x<136
  · have e := (List.all_eq_true.mp cert128) (x-128) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 128+(x-128)=x by omega] using he
  by_cases h136 : x<144
  · have e := (List.all_eq_true.mp cert136) (x-136) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 136+(x-136)=x by omega] using he
  by_cases h144 : x<152
  · have e := (List.all_eq_true.mp cert144) (x-144) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 144+(x-144)=x by omega] using he
  by_cases h152 : x<160
  · have e := (List.all_eq_true.mp cert152) (x-152) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 152+(x-152)=x by omega] using he
  by_cases h160 : x<168
  · have e := (List.all_eq_true.mp cert160) (x-160) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 160+(x-160)=x by omega] using he
  by_cases h168 : x<172
  · have e := (List.all_eq_true.mp cert168) (x-168) (List.mem_range.mpr (by omega))
    have he := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
    simpa only [show 168+(x-168)=x by omega] using he
  omega

set_option maxRecDepth 65536 in
private theorem eq_window : (List.range 30).all (fun i => (List.range 31).all (fun y => decide (grid (110+i) y=grid (142+i) y)))=true := by decide +kernel

private theorem period {T : ℕ → ℕ → ℕ} (h : Good T) : ∀ i, ∀ y≤30, T (110+i) y=T (142+i) y := by
  apply equal_future (as_mex h)
  intro i hi y hy
  have eq := table_correct (as_mex h)
  rw [eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega)]
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp eq_window) i (List.mem_range.mpr hi))) y (List.mem_range.mpr (by omega)))

private theorem progressions_rows {T : ℕ → ℕ → ℕ} (h : Good T) (n : ℕ) (hn : 110≤n)
    (hr : n%32=29 ∨ n%32=30) : ∀ c<7, ∃ y≤30, T y y=c ∧ T n y=c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<142
    · have eq := table_correct (as_mex h)
      intro c hc
      rcases hr with h | h
      · have nx : n=125 := by omega
        subst n
        interval_cases c
        · refine ⟨0,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨1,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨5,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨11,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨13,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨25,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨29,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
      · have nx : n=126 := by omega
        subst n
        interval_cases c
        · refine ⟨0,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨2,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨5,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨6,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨14,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨22,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
        · refine ⟨30,by decide,?_,?_⟩ <;> rw [eq _ (by decide) _ (by decide)] <;> decide +kernel
    · have lo : 110≤n-32 := by omega
      have residues : (n-32)%32=29 ∨ (n-32)%32=30 := by omega
      intro c hc
      obtain ⟨y,hy,diag,row⟩ := ih (n-32) (by omega) lo residues c hc
      have step := period h (n-142) y hy
      rw [show 110+(n-142)=n-32 by omega, show 142+(n-142)=n by omega] at step
      exact ⟨y,hy,diag,step.symm.trans row⟩

/-- Positive-density lower bound on two explicitly determined arithmetic progressions. -/
theorem progression_bound {T : ℕ → ℕ → ℕ} (h : Good T) (n : ℕ) (hn : 110≤n)
    (hr : n%32=29 ∨ n%32=30) : 7 ≤ T n n := by
  apply (matching_iff h n 7).mpr
  intro c hc
  obtain ⟨y,hy,diag,row⟩ := progressions_rows h n hn hr c hc
  exact ⟨y,by omega,diag,row⟩


end OMA.R_oeis_a401737_R1.Certificate

theorem OMA.solution : OMA.R_oeis_a401737_R1.H1 := fun _ h n hn hr => OMA.R_oeis_a401737_R1.Certificate.progression_bound h n hn hr
