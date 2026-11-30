import OMAReductions.R_oeis_a336344_R1_H2_R2

/-! The even numerator families use explicit Euclidean quotients. Each formula
below reconstructs both rational functions for every parameter by polynomial
identities. We use chuyeow's registered terminal and prepend lemmas and follow
the polynomial-quotient method of JinhyeokYun and vidvudsc. These classes lie
in the three progressions left by muhuuh's reduction. -/
namespace A336344EvenFamilies
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

def Has (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma from_chains {a b l u v d n k : ℕ}
    (hs : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l)
    (hq : 0 < v ∧ v < u ∧ Nat.gcd u v = 1 ∧ cfLen u v = d)
    (ha : a = n) (hb : b = k) (hu : u = n^2) (hv : v = k^2) (hl : d = 2*l) : Has n := by
  subst a; subst b; subst u; subst v
  exact ⟨k,hs.1,hs.2.1.le,hs.2.2.1,by rw [hq.2.2.2,hs.2.2.2,hl]⟩

set_option maxHeartbeats 2000000 in
lemma tail0 (t : ℕ) : Has (546+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (33+16*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (6) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (4) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (9) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (2) (by omega) u8
  have u10 := prepend (8+4*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (546+256*t)) (k := (269+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init0_1 : Has 290 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (3) (by omega) s1
  have s3 := prepend (2) (by omega) s2
  have s4 := prepend (7) (by omega) s3
  have u0 := terminal (2) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (4) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (3) (by omega) u7
  have u9 := prepend (55) (by omega) u8
  exact from_chains (n := 290) (k := 39) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family0 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 34) : Has n := by
  by_cases h1 : n = 290
  · rw [h1]; exact init0_1
  let t := (n - 546) / 256
  have he : n = 546+256*t := by dsimp [t]; omega
  rw [he]; exact tail0 t

set_option maxHeartbeats 2000000 in
lemma tail1 (t : ℕ) : Has (370+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (22+16*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (11) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (6) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (5+4*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (370+256*t)) (k := (181+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init1_0 : Has 114 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (12) (by omega) s0
  have s2 := prepend (3) (by omega) s1
  have u0 := terminal (9) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (35) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (9) (by omega) u4
  exact from_chains (n := 114) (k := 37) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family1 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 114) : Has n := by
  by_cases h0 : n = 114
  · rw [h0]; exact init1_0
  let t := (n - 370) / 256
  have he : n = 370+256*t := by dsimp [t]; omega
  rw [he]; exact tail1 t

set_option maxHeartbeats 2000000 in
lemma tail2 (t : ℕ) : Has (386+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (23+16*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (3) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (11) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (5) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (5+4*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (386+256*t)) (k := (189+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init2_0 : Has 130 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (43) (by omega) s0
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1877) (by omega) u2
  exact from_chains (n := 130) (k := 3) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family2 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 130) : Has n := by
  by_cases h0 : n = 130
  · rw [h0]; exact init2_0
  let t := (n - 386) / 256
  have he : n = 386+256*t := by dsimp [t]; omega
  rw [he]; exact tail2 t

set_option maxHeartbeats 2000000 in
lemma tail3 (t : ℕ) : Has (658+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (40+16*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (8) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (10) (by omega) u8
  have u10 := prepend (10+4*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (658+256*t)) (k := (325+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init3_0 : Has 146 := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (6) (by omega) s2
  have u0 := terminal (6) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (40) (by omega) u6
  exact from_chains (n := 146) (k := 23) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init3_1 : Has 402 := by
  have s0 := terminal (11) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (17) (by omega) s1
  have u0 := terminal (5) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (23) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (305) (by omega) u4
  exact from_chains (n := 402) (k := 23) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family3 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 146) : Has n := by
  by_cases h0 : n = 146
  · rw [h0]; exact init3_0
  by_cases h1 : n = 402
  · rw [h1]; exact init3_1
  let t := (n - 658) / 256
  have he : n = 658+256*t := by dsimp [t]; omega
  rw [he]; exact tail3 t

set_option maxHeartbeats 2000000 in
lemma tail4 (t : ℕ) : Has (466+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (28+16*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (4) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (6) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (10) (by omega) u8
  have u10 := prepend (7+4*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (466+256*t)) (k := (229+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init4_0 : Has 210 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (6) (by omega) s0
  have s2 := prepend (16) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (17) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (260) (by omega) u4
  exact from_chains (n := 210) (k := 13) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family4 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 210) : Has n := by
  by_cases h0 : n = 210
  · rw [h0]; exact init4_0
  let t := (n - 466) / 256
  have he : n = 466+256*t := by dsimp [t]; omega
  rw [he]; exact tail4 t

set_option maxHeartbeats 2000000 in
lemma tail5 (t : ℕ) : Has (738+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (45+16*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (24) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (9) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (2) (by omega) u8
  have u10 := prepend (11+4*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (738+256*t)) (k := (365+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init5_0 : Has 226 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (3) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (7) (by omega) s3
  have u0 := terminal (3) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (4) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (60) (by omega) u8
  exact from_chains (n := 226) (k := 29) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init5_1 : Has 482 := by
  have s0 := terminal (20) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (22) (by omega) s1
  have u0 := terminal (5) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (4) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (526) (by omega) u4
  exact from_chains (n := 482) (k := 21) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family5 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 226) : Has n := by
  by_cases h0 : n = 226
  · rw [h0]; exact init5_0
  by_cases h1 : n = 482
  · rw [h1]; exact init5_1
  let t := (n - 738) / 256
  have he : n = 738+256*t := by dsimp [t]; omega
  rw [he]; exact tail5 t

set_option maxHeartbeats 2000000 in
lemma tail6 (t : ℕ) : Has (4106+2048*t) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (127+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (9) (by omega)
  have u1 := prepend (16) (by omega) u0
  have u2 := prepend (7) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (6) (by omega) u4
  have u6 := prepend (8) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (31+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (4106+2048*t)) (k := (2045+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init6_1 : Has 2058 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (7) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (34) (by omega) s3
  have u0 := terminal (2) (by omega)
  have u1 := prepend (8) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (1216) (by omega) u8
  exact from_chains (n := 2058) (k := 59) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family6 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 10) : Has n := by
  by_cases h1 : n = 2058
  · rw [h1]; exact init6_1
  let t := (n - 4106) / 2048
  have he : n = 4106+2048*t := by dsimp [t]; omega
  rw [he]; exact tail6 t

set_option maxHeartbeats 2000000 in
lemma tail7 (t : ℕ) : Has (4122+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (128+64*t) (by omega) s1
  have s3 := prepend (2) (by omega) s2
  have u0 := terminal (24) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (40) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (63) (by omega) u4
  have u6 := prepend (32+16*t) (by omega) u5
  have u7 := prepend (4) (by omega) u6
  exact from_chains (n := (4122+2048*t)) (k := (2053+1024*t)) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init7_1 : Has 2074 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (691) (by omega) s0
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (477941) (by omega) u2
  exact from_chains (n := 2074) (k := 3) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family7 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 26) : Has n := by
  by_cases h1 : n = 2074
  · rw [h1]; exact init7_1
  let t := (n - 4122) / 2048
  have he : n = 4122+2048*t := by dsimp [t]; omega
  rw [he]; exact tail7 t

set_option maxHeartbeats 2000000 in
lemma tail8 (t : ℕ) : Has (2322+2048*t) := by
  have s0 := terminal (16) (by omega)
  have s1 := prepend (72+64*t) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have u0 := terminal (93) (by omega)
  have u1 := prepend (11) (by omega) u0
  have u2 := prepend (1+1*t) (by omega) u1
  have u3 := prepend (21) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (17+16*t) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (3) (by omega) u6
  exact from_chains (n := (2322+2048*t)) (k := (1169+1024*t)) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init8_0 : Has 274 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (91) (by omega) s0
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (8341) (by omega) u2
  exact from_chains (n := 274) (k := 3) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family8 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 274) : Has n := by
  by_cases h0 : n = 274
  · rw [h0]; exact init8_0
  let t := (n - 2322) / 2048
  have he : n = 2322+2048*t := by dsimp [t]; omega
  rw [he]; exact tail8 t

set_option maxHeartbeats 2000000 in
lemma tail9 (t : ℕ) : Has (2370+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (73+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (6) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (9) (by omega) u5
  have u7 := prepend (1+1*t) (by omega) u6
  have u8 := prepend (21) (by omega) u7
  have u9 := prepend (3) (by omega) u8
  have u10 := prepend (18+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (2370+2048*t)) (k := (1177+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init9_0 : Has 322 := by
  have s0 := terminal (16) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (18) (by omega) s1
  have u0 := terminal (4) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (358) (by omega) u4
  exact from_chains (n := 322) (k := 17) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family9 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 322) : Has n := by
  by_cases h0 : n = 322
  · rw [h0]; exact init9_0
  let t := (n - 2370) / 2048
  have he : n = 2370+2048*t := by dsimp [t]; omega
  rw [he]; exact tail9 t

set_option maxHeartbeats 2000000 in
lemma tail10 (t : ℕ) : Has (4450+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (138+64*t) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have s6 := prepend (1) (by omega) s5
  have u0 := terminal (3) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (50) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (2) (by omega) u7
  have u9 := prepend (20) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (33+16*t) (by omega) u10
  have u12 := prepend (1) (by omega) u11
  have u13 := prepend (3) (by omega) u12
  exact from_chains (n := (4450+2048*t)) (k := (2233+1024*t)) s6 u13 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init10_0 : Has 354 := by
  have s0 := terminal (4) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (70) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (5012) (by omega) u4
  exact from_chains (n := 354) (k := 5) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init10_1 : Has 2402 := by
  have s0 := terminal (8) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (266) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (8) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (71229) (by omega) u4
  exact from_chains (n := 2402) (k := 9) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family10 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 354) : Has n := by
  by_cases h0 : n = 354
  · rw [h0]; exact init10_0
  by_cases h1 : n = 2402
  · rw [h1]; exact init10_1
  let t := (n - 4450) / 2048
  have he : n = 4450+2048*t := by dsimp [t]; omega
  rw [he]; exact tail10 t

set_option maxHeartbeats 2000000 in
lemma tail11 (t : ℕ) : Has (4706+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (146+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (3) (by omega)
  have u1 := prepend (340) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (36+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (4706+2048*t)) (k := (2345+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init11_0 : Has 610 := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (87) (by omega) s0
  have u0 := terminal (6) (by omega)
  have u1 := prepend (7) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (7593) (by omega) u2
  exact from_chains (n := 610) (k := 7) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init11_1 : Has 2658 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (16) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (75) (by omega) s2
  have u0 := terminal (3) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (6) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (5767) (by omega) u6
  exact from_chains (n := 2658) (k := 35) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family11 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 610) : Has n := by
  by_cases h0 : n = 610
  · rw [h0]; exact init11_0
  by_cases h1 : n = 2658
  · rw [h1]; exact init11_1
  let t := (n - 4706) / 2048
  have he : n = 4706+2048*t := by dsimp [t]; omega
  rw [he]; exact tail11 t

set_option maxHeartbeats 2000000 in
lemma tail12 (t : ℕ) : Has (2698+2048*t) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (83+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (44) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (11) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (4) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (3) (by omega) u7
  have u9 := prepend (20+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (2698+2048*t)) (k := (1357+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init12_0 : Has 650 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (9) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (8) (by omega) s3
  have u0 := terminal (2) (by omega)
  have u1 := prepend (4) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (7) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (3) (by omega) u7
  have u9 := prepend (79) (by omega) u8
  exact from_chains (n := 650) (k := 73) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family12 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 650) : Has n := by
  by_cases h0 : n = 650
  · rw [h0]; exact init12_0
  let t := (n - 2698) / 2048
  have he : n = 2698+2048*t := by dsimp [t]; omega
  rw [he]; exact tail12 t

set_option maxHeartbeats 2000000 in
lemma tail13 (t : ℕ) : Has (4770+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (148+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (19) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (8) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (3) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (12) (by omega) u8
  have u10 := prepend (37+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (4770+2048*t)) (k := (2377+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init13_0 : Has 674 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (3) (by omega) s1
  have s3 := prepend (29) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (11) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (858) (by omega) u6
  exact from_chains (n := 674) (k := 23) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init13_1 : Has 2722 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (907) (by omega) s0
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (823253) (by omega) u2
  exact from_chains (n := 2722) (k := 3) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family13 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 674) : Has n := by
  by_cases h0 : n = 674
  · rw [h0]; exact init13_0
  by_cases h1 : n = 2722
  · rw [h1]; exact init13_1
  let t := (n - 4770) / 2048
  have he : n = 4770+2048*t := by dsimp [t]; omega
  rw [he]; exact tail13 t

set_option maxHeartbeats 2000000 in
lemma tail14 (t : ℕ) : Has (2810+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (87+64*t) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have u0 := terminal (68) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (9) (by omega) u4
  have u6 := prepend (7) (by omega) u5
  have u7 := prepend (21+16*t) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (3) (by omega) u8
  exact from_chains (n := (2810+2048*t)) (k := (1413+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init14_0 : Has 762 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (9) (by omega) s0
  have s2 := prepend (40) (by omega) s1
  have u0 := terminal (4) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (5) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (1608) (by omega) u4
  exact from_chains (n := 762) (k := 19) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family14 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 762) : Has n := by
  by_cases h0 : n = 762
  · rw [h0]; exact init14_0
  let t := (n - 2810) / 2048
  have he : n = 2810+2048*t := by dsimp [t]; omega
  rw [he]; exact tail14 t

set_option maxHeartbeats 2000000 in
lemma tail15 (t : ℕ) : Has (4866+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (151+64*t) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have s6 := prepend (1) (by omega) s5
  have u0 := terminal (7) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (4) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (5) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (11) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (4) (by omega) u9
  have u11 := prepend (37+16*t) (by omega) u10
  have u12 := prepend (1) (by omega) u11
  have u13 := prepend (3) (by omega) u12
  exact from_chains (n := (4866+2048*t)) (k := (2441+1024*t)) s6 u13 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init15_0 : Has 770 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (59) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (11) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (3508) (by omega) u4
  exact from_chains (n := 770) (k := 13) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init15_1 : Has 2818 := by
  have s0 := terminal (17) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (80) (by omega) s2
  have u0 := terminal (4) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (11) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (4) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (6482) (by omega) u6
  exact from_chains (n := 2818) (k := 35) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family15 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 770) : Has n := by
  by_cases h0 : n = 770
  · rw [h0]; exact init15_0
  by_cases h1 : n = 2818
  · rw [h1]; exact init15_1
  let t := (n - 4866) / 2048
  have he : n = 4866+2048*t := by dsimp [t]; omega
  rw [he]; exact tail15 t

set_option maxHeartbeats 2000000 in
lemma tail16 (t : ℕ) : Has (2938+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (91+64*t) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have u0 := terminal (12) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (25) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (9) (by omega) u4
  have u6 := prepend (7) (by omega) u5
  have u7 := prepend (22+16*t) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (3) (by omega) u8
  exact from_chains (n := (2938+2048*t)) (k := (1477+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init16_0 : Has 890 := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (7) (by omega) s1
  have s3 := prepend (14) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (80) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (199) (by omega) u6
  exact from_chains (n := 890) (k := 63) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family16 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 890) : Has n := by
  by_cases h0 : n = 890
  · rw [h0]; exact init16_0
  let t := (n - 2938) / 2048
  have he : n = 2938+2048*t := by dsimp [t]; omega
  rw [he]; exact tail16 t

set_option maxHeartbeats 2000000 in
lemma tail17 (t : ℕ) : Has (3010+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (93+64*t) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have s6 := prepend (1) (by omega) s5
  have u0 := terminal (2) (by omega)
  have u1 := prepend (8) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (19) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (2) (by omega) u7
  have u9 := prepend (2) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (22+16*t) (by omega) u10
  have u12 := prepend (1) (by omega) u11
  have u13 := prepend (3) (by omega) u12
  exact from_chains (n := (3010+2048*t)) (k := (1513+1024*t)) s6 u13 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init17_0 : Has 962 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (87) (by omega) s1
  have u0 := terminal (3) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (7648) (by omega) u4
  exact from_chains (n := 962) (k := 11) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family17 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 962) : Has n := by
  by_cases h0 : n = 962
  · rw [h0]; exact init17_0
  let t := (n - 3010) / 2048
  have he : n = 3010+2048*t := by dsimp [t]; omega
  rw [he]; exact tail17 t

set_option maxHeartbeats 2000000 in
lemma tail18 (t : ℕ) : Has (3138+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (97+64*t) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have s6 := prepend (1) (by omega) s5
  have u0 := terminal (29) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (8) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (2) (by omega) u7
  have u9 := prepend (2) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (23+16*t) (by omega) u10
  have u12 := prepend (1) (by omega) u11
  have u13 := prepend (3) (by omega) u12
  exact from_chains (n := (3138+2048*t)) (k := (1577+1024*t)) s6 u13 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init18_0 : Has 1090 := by
  have s0 := terminal (9) (by omega)
  have s1 := prepend (121) (by omega) s0
  have u0 := terminal (8) (by omega)
  have u1 := prepend (9) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (14667) (by omega) u2
  exact from_chains (n := 1090) (k := 9) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family18 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1090) : Has n := by
  by_cases h0 : n = 1090
  · rw [h0]; exact init18_0
  let t := (n - 3138) / 2048
  have he : n = 3138+2048*t := by dsimp [t]; omega
  rw [he]; exact tail18 t

set_option maxHeartbeats 2000000 in
lemma tail19 (t : ℕ) : Has (3170+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (98+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (12) (by omega)
  have u1 := prepend (21) (by omega) u0
  have u2 := prepend (4) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (24+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (3170+2048*t)) (k := (1577+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init19_0 : Has 1122 := by
  have s0 := terminal (8) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (5) (by omega) s1
  have s3 := prepend (21) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (15) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (4) (by omega) u4
  have u6 := prepend (6) (by omega) u5
  have u7 := prepend (448) (by omega) u6
  exact from_chains (n := 1122) (k := 53) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family19 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1122) : Has n := by
  by_cases h0 : n = 1122
  · rw [h0]; exact init19_0
  let t := (n - 3170) / 2048
  have he : n = 3170+2048*t := by dsimp [t]; omega
  rw [he]; exact tail19 t

set_option maxHeartbeats 2000000 in
lemma tail20 (t : ℕ) : Has (3234+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (100+64*t) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have s6 := prepend (1) (by omega) s5
  have u0 := terminal (2) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (5) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (5) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  have u10 := prepend (2) (by omega) u9
  have u11 := prepend (24+16*t) (by omega) u10
  have u12 := prepend (1) (by omega) u11
  have u13 := prepend (3) (by omega) u12
  exact from_chains (n := (3234+2048*t)) (k := (1625+1024*t)) s6 u13 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init20_0 : Has 1186 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (237) (by omega) s0
  have u0 := terminal (4) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (56263) (by omega) u2
  exact from_chains (n := 1186) (k := 5) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family20 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1186) : Has n := by
  by_cases h0 : n = 1186
  · rw [h0]; exact init20_0
  let t := (n - 3234) / 2048
  have he : n = 3234+2048*t := by dsimp [t]; omega
  rw [he]; exact tail20 t

set_option maxHeartbeats 2000000 in
lemma tail21 (t : ℕ) : Has (3242+2048*t) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (100+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (26) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (9) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (15) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (24+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3242+2048*t)) (k := (1629+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init21_0 : Has 1194 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (170) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (29094) (by omega) u6
  exact from_chains (n := 1194) (k := 7) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family21 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1194) : Has n := by
  by_cases h0 : n = 1194
  · rw [h0]; exact init21_0
  let t := (n - 3242) / 2048
  have he : n = 3242+2048*t := by dsimp [t]; omega
  rw [he]; exact tail21 t

set_option maxHeartbeats 2000000 in
lemma tail22 (t : ℕ) : Has (3266+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (101+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (5) (by omega) u2
  have u4 := prepend (5) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1+1*t) (by omega) u6
  have u8 := prepend (21) (by omega) u7
  have u9 := prepend (3) (by omega) u8
  have u10 := prepend (25+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (3266+2048*t)) (k := (1625+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init22_0 : Has 1218 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (6) (by omega) s1
  have s3 := prepend (17) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (29) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (294) (by omega) u6
  exact from_chains (n := 1218) (k := 71) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family22 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1218) : Has n := by
  by_cases h0 : n = 1218
  · rw [h0]; exact init22_0
  let t := (n - 3266) / 2048
  have he : n = 3266+2048*t := by dsimp [t]; omega
  rw [he]; exact tail22 t

set_option maxHeartbeats 2000000 in
lemma tail23 (t : ℕ) : Has (3370+2048*t) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (104+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (9) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (16) (by omega) u1
  have u3 := prepend (6) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (15) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (25+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3370+2048*t)) (k := (1693+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init23_0 : Has 1322 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (7) (by omega) s0
  have s2 := prepend (88) (by omega) s1
  have u0 := terminal (3) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (15) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (7767) (by omega) u4
  exact from_chains (n := 1322) (k := 15) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family23 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1322) : Has n := by
  by_cases h0 : n = 1322
  · rw [h0]; exact init23_0
  let t := (n - 3370) / 2048
  have he : n = 3370+2048*t := by dsimp [t]; omega
  rw [he]; exact tail23 t

set_option maxHeartbeats 2000000 in
lemma tail24 (t : ℕ) : Has (5610+2048*t) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (174+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (5) (by omega)
  have u1 := prepend (6) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (6) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (63) (by omega) u7
  have u9 := prepend (43+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (5610+2048*t)) (k := (2813+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init24_0 : Has 1514 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (168) (by omega) s1
  have u0 := terminal (11) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (28298) (by omega) u4
  exact from_chains (n := 1514) (k := 9) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init24_1 : Has 3562 := by
  have s0 := terminal (6) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (508) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (4) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (258935) (by omega) u4
  exact from_chains (n := 3562) (k := 7) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family24 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1514) : Has n := by
  by_cases h0 : n = 1514
  · rw [h0]; exact init24_0
  by_cases h1 : n = 3562
  · rw [h1]; exact init24_1
  let t := (n - 5610) / 2048
  have he : n = 5610+2048*t := by dsimp [t]; omega
  rw [he]; exact tail24 t

set_option maxHeartbeats 2000000 in
lemma tail25 (t : ℕ) : Has (3586+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (111+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (204) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (4) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (4) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (4) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (27+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (3586+2048*t)) (k := (1785+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init25_0 : Has 1538 := by
  have s0 := terminal (8) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (90) (by omega) s1
  have u0 := terminal (5) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (12) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (8184) (by omega) u4
  exact from_chains (n := 1538) (k := 17) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family25 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1538) : Has n := by
  by_cases h0 : n = 1538
  · rw [h0]; exact init25_0
  let t := (n - 3586) / 2048
  have he : n = 3586+2048*t := by dsimp [t]; omega
  rw [he]; exact tail25 t

set_option maxHeartbeats 2000000 in
lemma tail26 (t : ℕ) : Has (3778+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (117+64*t) (by omega) s3
  have s5 := prepend (2) (by omega) s4
  have u0 := terminal (6) (by omega)
  have u1 := prepend (4) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (5) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1+1*t) (by omega) u6
  have u8 := prepend (21) (by omega) u7
  have u9 := prepend (3) (by omega) u8
  have u10 := prepend (29+16*t) (by omega) u9
  have u11 := prepend (4) (by omega) u10
  exact from_chains (n := (3778+2048*t)) (k := (1881+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init26_0 : Has 1730 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have s5 := prepend (82) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (1) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (6786) (by omega) u10
  exact from_chains (n := 1730) (k := 21) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family26 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1730) : Has n := by
  by_cases h0 : n = 1730
  · rw [h0]; exact init26_0
  let t := (n - 3778) / 2048
  have he : n = 3778+2048*t := by dsimp [t]; omega
  rw [he]; exact tail26 t

set_option maxHeartbeats 2000000 in
lemma tail27 (t : ℕ) : Has (3850+2048*t) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (119+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (4) (by omega)
  have u1 := prepend (4) (by omega) u0
  have u2 := prepend (60) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (6) (by omega) u4
  have u6 := prepend (8) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (29+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (3850+2048*t)) (k := (1917+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init27_0 : Has 1802 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (12) (by omega) s0
  have s2 := prepend (72) (by omega) s1
  have u0 := terminal (32) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (8) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (5195) (by omega) u4
  exact from_chains (n := 1802) (k := 25) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family27 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1802) : Has n := by
  by_cases h0 : n = 1802
  · rw [h0]; exact init27_0
  let t := (n - 3850) / 2048
  have he : n = 3850+2048*t := by dsimp [t]; omega
  rw [he]; exact tail27 t

set_option maxHeartbeats 2000000 in
lemma tail28 (t : ℕ) : Has (4134+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (128+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (8) (by omega)
  have u1 := prepend (15) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (6) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (7) (by omega) u5
  have u7 := prepend (9) (by omega) u6
  have u8 := prepend (32+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (4134+2048*t)) (k := (2059+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init28_1 : Has 2086 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (417) (by omega) s0
  have u0 := terminal (4) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (174055) (by omega) u2
  exact from_chains (n := 2086) (k := 5) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family28 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 38) : Has n := by
  by_cases h1 : n = 2086
  · rw [h1]; exact init28_1
  let t := (n - 4134) / 2048
  have he : n = 4134+2048*t := by dsimp [t]; omega
  rw [he]; exact tail28 t

set_option maxHeartbeats 2000000 in
lemma tail29 (t : ℕ) : Has (4262+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (132+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (16) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (14) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (7) (by omega) u5
  have u7 := prepend (9) (by omega) u6
  have u8 := prepend (33+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (4262+2048*t)) (k := (2123+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init29_0 : Has 166 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (55) (by omega) s0
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (3061) (by omega) u2
  exact from_chains (n := 166) (k := 3) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init29_1 : Has 2214 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (316) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (7) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (100036) (by omega) u4
  exact from_chains (n := 2214) (k := 7) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family29 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 166) : Has n := by
  by_cases h0 : n = 166
  · rw [h0]; exact init29_0
  by_cases h1 : n = 2214
  · rw [h1]; exact init29_1
  let t := (n - 4262) / 2048
  have he : n = 4262+2048*t := by dsimp [t]; omega
  rw [he]; exact tail29 t

set_option maxHeartbeats 2000000 in
lemma tail30 (t : ℕ) : Has (2406+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (74+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (4) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (7) (by omega) u3
  have u5 := prepend (6) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (63) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (17+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (2406+2048*t)) (k := (1211+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init30_0 : Has 358 := by
  have s0 := terminal (6) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (27) (by omega) s2
  have u0 := terminal (5) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (758) (by omega) u6
  exact from_chains (n := 358) (k := 13) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family30 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 358) : Has n := by
  by_cases h0 : n = 358
  · rw [h0]; exact init30_0
  let t := (n - 2406) / 2048
  have he : n = 2406+2048*t := by dsimp [t]; omega
  rw [he]; exact tail30 t

set_option maxHeartbeats 2000000 in
lemma tail31 (t : ℕ) : Has (4486+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (139+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (36) (by omega) u0
  have u2 := prepend (13) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (3) (by omega) u6
  have u8 := prepend (4) (by omega) u7
  have u9 := prepend (34+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (4486+2048*t)) (k := (2251+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init31_0 : Has 390 := by
  have s0 := terminal (22) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (16) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (12) (by omega) u0
  have u2 := prepend (10) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (287) (by omega) u4
  exact from_chains (n := 390) (k := 23) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init31_1 : Has 2438 := by
  have s0 := terminal (8) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (270) (by omega) s1
  have u0 := terminal (4) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (73380) (by omega) u4
  exact from_chains (n := 2438) (k := 9) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family31 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 390) : Has n := by
  by_cases h0 : n = 390
  · rw [h0]; exact init31_0
  by_cases h1 : n = 2438
  · rw [h1]; exact init31_1
  let t := (n - 4486) / 2048
  have he : n = 4486+2048*t := by dsimp [t]; omega
  rw [he]; exact tail31 t

set_option maxHeartbeats 2000000 in
lemma tail32 (t : ℕ) : Has (2534+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (78+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (3) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (4) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (4) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (63) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (18+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (2534+2048*t)) (k := (1275+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init32_0 : Has 486 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (97) (by omega) s0
  have u0 := terminal (4) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (9447) (by omega) u2
  exact from_chains (n := 486) (k := 5) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family32 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 486) : Has n := by
  by_cases h0 : n = 486
  · rw [h0]; exact init32_0
  let t := (n - 2534) / 2048
  have he : n = 2534+2048*t := by dsimp [t]; omega
  rw [he]; exact tail32 t

set_option maxHeartbeats 2000000 in
lemma tail33 (t : ℕ) : Has (2662+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (82+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (5) (by omega) u1
  have u3 := prepend (8) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (1+1*t) (by omega) u5
  have u7 := prepend (63) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (19+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (2662+2048*t)) (k := (1339+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init33_0 : Has 614 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (47) (by omega) s1
  have u0 := terminal (3) (by omega)
  have u1 := prepend (13) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2230) (by omega) u4
  exact from_chains (n := 614) (k := 13) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family33 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 614) : Has n := by
  by_cases h0 : n = 614
  · rw [h0]; exact init33_0
  let t := (n - 2662) / 2048
  have he : n = 2662+2048*t := by dsimp [t]; omega
  rw [he]; exact tail33 t

set_option maxHeartbeats 2000000 in
lemma tail34 (t : ℕ) : Has (3590+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (111+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (17) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (27) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (3) (by omega) u6
  have u8 := prepend (4) (by omega) u7
  have u9 := prepend (27+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3590+2048*t)) (k := (1803+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init34_0 : Has 1542 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (308) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (95110) (by omega) u4
  exact from_chains (n := 1542) (k := 5) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family34 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1542) : Has n := by
  by_cases h0 : n = 1542
  · rw [h0]; exact init34_0
  let t := (n - 3590) / 2048
  have he : n = 3590+2048*t := by dsimp [t]; omega
  rw [he]; exact tail34 t

set_option maxHeartbeats 2000000 in
lemma tail35 (t : ℕ) : Has (3878+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (120+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (4) (by omega)
  have u1 := prepend (63) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (7) (by omega) u5
  have u7 := prepend (9) (by omega) u6
  have u8 := prepend (30+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (3878+2048*t)) (k := (1931+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init35_0 : Has 1830 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (1) (by omega) s2
  have s4 := prepend (79) (by omega) s3
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (12) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (6330) (by omega) u8
  exact from_chains (n := 1830) (k := 23) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family35 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1830) : Has n := by
  by_cases h0 : n = 1830
  · rw [h0]; exact init35_0
  let t := (n - 3878) / 2048
  have he : n = 3878+2048*t := by dsimp [t]; omega
  rw [he]; exact tail35 t

set_option maxHeartbeats 2000000 in
lemma tail36 (t : ℕ) : Has (4006+2048*t) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (124+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (113) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (15) (by omega) u6
  have u8 := prepend (2) (by omega) u7
  have u9 := prepend (30+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (4006+2048*t)) (k := (2011+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init36_0 : Has 1958 := by
  have s0 := terminal (4) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (217) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (47330) (by omega) u6
  exact from_chains (n := 1958) (k := 9) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family36 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1958) : Has n := by
  by_cases h0 : n = 1958
  · rw [h0]; exact init36_0
  let t := (n - 4006) / 2048
  have he : n = 4006+2048*t := by dsimp [t]; omega
  rw [he]; exact tail36 t

set_option maxHeartbeats 2000000 in
lemma tail37 (t : ℕ) : Has (286+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (17+16*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (25) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (10) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (3+4*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (286+256*t)) (k := (147+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family37 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 30) : Has n := by
  let t := (n - 286) / 256
  have he : n = 286+256*t := by dsimp [t]; omega
  rw [he]; exact tail37 t

set_option maxHeartbeats 2000000 in
lemma tail38 (t : ℕ) : Has (574+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (35+16*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (42) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (6) (by omega) u7
  have u9 := prepend (8+4*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (574+256*t)) (k := (291+128*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init38_1 : Has 318 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (11) (by omega) s1
  have s3 := prepend (9) (by omega) s2
  have u0 := terminal (4) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (11) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (4) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (82) (by omega) u6
  exact from_chains (n := 318) (k := 35) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family38 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 62) : Has n := by
  by_cases h1 : n = 318
  · rw [h1]; exact init38_1
  let t := (n - 574) / 256
  have he : n = 574+256*t := by dsimp [t]; omega
  rw [he]; exact tail38 t

set_option maxHeartbeats 2000000 in
lemma tail39 (t : ℕ) : Has (446+256*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (27+16*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (128) (by omega)
  have u1 := prepend (1+1*t) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (6+4*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (446+256*t)) (k := (219+128*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init39_0 : Has 190 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (5) (by omega) s1
  have s3 := prepend (11) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (10) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (124) (by omega) u6
  exact from_chains (n := 190) (k := 17) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family39 (n : ℕ) (hn : 71 ≤ n) (hr : n % 256 = 190) : Has n := by
  by_cases h0 : n = 190
  · rw [h0]; exact init39_0
  let t := (n - 446) / 256
  have he : n = 446+256*t := by dsimp [t]; omega
  rw [he]; exact tail39 t

set_option maxHeartbeats 2000000 in
lemma tail40 (t : ℕ) : Has (4254+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (132+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (20) (by omega)
  have u1 := prepend (12) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (21) (by omega) u6
  have u8 := prepend (33+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (4254+2048*t)) (k := (2119+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init40_0 : Has 158 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (3) (by omega) s1
  have s3 := prepend (9) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (6) (by omega) u0
  have u2 := prepend (2) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (86) (by omega) u6
  exact from_chains (n := 158) (k := 17) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init40_1 : Has 2206 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (9) (by omega) s0
  have s2 := prepend (116) (by omega) s1
  have u0 := terminal (4) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (5) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (13480) (by omega) u4
  exact from_chains (n := 2206) (k := 19) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family40 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 158) : Has n := by
  by_cases h0 : n = 158
  · rw [h0]; exact init40_0
  by_cases h1 : n = 2206
  · rw [h1]; exact init40_1
  let t := (n - 4254) / 2048
  have he : n = 4254+2048*t := by dsimp [t]; omega
  rw [he]; exact tail40 t

set_option maxHeartbeats 2000000 in
lemma tail41 (t : ℕ) : Has (2526+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (78+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (8) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (29) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (4) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (11) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (18+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (2526+2048*t)) (k := (1271+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init41_0 : Has 478 := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend (2) (by omega) s0
  have s2 := prepend (43) (by omega) s1
  have u0 := terminal (3) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (1888) (by omega) u4
  exact from_chains (n := 478) (k := 11) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family41 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 478) : Has n := by
  by_cases h0 : n = 478
  · rw [h0]; exact init41_0
  let t := (n - 2526) / 2048
  have he : n = 2526+2048*t := by dsimp [t]; omega
  rw [he]; exact tail41 t

set_option maxHeartbeats 2000000 in
lemma tail42 (t : ℕ) : Has (4606+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (143+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (204) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (4) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (5) (by omega) u7
  have u9 := prepend (35+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (4606+2048*t)) (k := (2311+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init42_0 : Has 510 := by
  have s0 := terminal (11) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (6) (by omega) s1
  have s3 := prepend (6) (by omega) s2
  have u0 := terminal (4) (by omega)
  have u1 := prepend (4) (by omega) u0
  have u2 := prepend (4) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (10) (by omega) u3
  have u5 := prepend (3) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (37) (by omega) u6
  exact from_chains (n := 510) (k := 83) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init42_1 : Has 2558 := by
  have s0 := terminal (4) (by omega)
  have s1 := prepend (4) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (121) (by omega) s2
  have u0 := terminal (17) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (3) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (14837) (by omega) u6
  exact from_chains (n := 2558) (k := 21) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family42 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 510) : Has n := by
  by_cases h0 : n = 510
  · rw [h0]; exact init42_0
  by_cases h1 : n = 2558
  · rw [h1]; exact init42_1
  let t := (n - 4606) / 2048
  have he : n = 4606+2048*t := by dsimp [t]; omega
  rw [he]; exact tail42 t

set_option maxHeartbeats 2000000 in
lemma tail43 (t : ℕ) : Has (3070+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (95+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (3) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (12) (by omega) u1
  have u3 := prepend (20) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (4) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (5) (by omega) u7
  have u9 := prepend (23+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3070+2048*t)) (k := (1543+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init43_0 : Has 1022 := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (4) (by omega) s1
  have s3 := prepend (26) (by omega) s2
  have u0 := terminal (14) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (3) (by omega) u1
  have u3 := prepend (3) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (686) (by omega) u6
  exact from_chains (n := 1022) (k := 39) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family43 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1022) : Has n := by
  by_cases h0 : n = 1022
  · rw [h0]; exact init43_0
  let t := (n - 3070) / 2048
  have he : n = 3070+2048*t := by dsimp [t]; omega
  rw [he]; exact tail43 t

set_option maxHeartbeats 2000000 in
lemma tail44 (t : ℕ) : Has (3422+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (106+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (19) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (8) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (4) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (11) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (25+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3422+2048*t)) (k := (1719+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init44_0 : Has 1374 := by
  have s0 := terminal (10) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (44) (by omega) s1
  have u0 := terminal (4) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (27) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (1964) (by omega) u4
  exact from_chains (n := 1374) (k := 31) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family44 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1374) : Has n := by
  by_cases h0 : n = 1374
  · rw [h0]; exact init44_0
  let t := (n - 3422) / 2048
  have he : n = 3422+2048*t := by dsimp [t]; omega
  rw [he]; exact tail44 t

set_option maxHeartbeats 2000000 in
lemma tail45 (t : ℕ) : Has (3486+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (108+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (3) (by omega)
  have u1 := prepend (341) (by omega) u0
  have u2 := prepend (1+1*t) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (2) (by omega) u6
  have u8 := prepend (2) (by omega) u7
  have u9 := prepend (26+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3486+2048*t)) (k := (1751+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init45_0 : Has 1438 := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (6) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (95) (by omega) s2
  have u0 := terminal (2) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (5) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (2) (by omega) u5
  have u7 := prepend (9190) (by omega) u6
  exact from_chains (n := 1438) (k := 15) s3 u7 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family45 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1438) : Has n := by
  by_cases h0 : n = 1438
  · rw [h0]; exact init45_0
  let t := (n - 3486) / 2048
  have he : n = 3486+2048*t := by dsimp [t]; omega
  rw [he]; exact tail45 t

set_option maxHeartbeats 2000000 in
lemma tail46 (t : ℕ) : Has (3582+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (111+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (341) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1+1*t) (by omega) u2
  have u4 := prepend (12) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (27+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (3582+2048*t)) (k := (1783+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init46_0 : Has 1534 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (511) (by omega) s0
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (261461) (by omega) u2
  exact from_chains (n := 1534) (k := 3) s1 u3 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family46 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1534) : Has n := by
  by_cases h0 : n = 1534
  · rw [h0]; exact init46_0
  let t := (n - 3582) / 2048
  have he : n = 3582+2048*t := by dsimp [t]; omega
  rw [he]; exact tail46 t

set_option maxHeartbeats 2000000 in
lemma tail47 (t : ℕ) : Has (3742+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (116+64*t) (by omega) s2
  have s4 := prepend (2) (by omega) s3
  have u0 := terminal (3) (by omega)
  have u1 := prepend (2) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (50) (by omega) u2
  have u4 := prepend (2) (by omega) u3
  have u5 := prepend (1+1*t) (by omega) u4
  have u6 := prepend (3) (by omega) u5
  have u7 := prepend (21) (by omega) u6
  have u8 := prepend (29+16*t) (by omega) u7
  have u9 := prepend (4) (by omega) u8
  exact from_chains (n := (3742+2048*t)) (k := (1863+1024*t)) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init47_0 : Has 1694 := by
  have s0 := terminal (4) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (130) (by omega) s1
  have u0 := terminal (2) (by omega)
  have u1 := prepend (3) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (1) (by omega) u2
  have u4 := prepend (10) (by omega) u3
  have u5 := prepend (16980) (by omega) u4
  exact from_chains (n := 1694) (k := 13) s2 u5 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family47 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1694) : Has n := by
  by_cases h0 : n = 1694
  · rw [h0]; exact init47_0
  let t := (n - 3742) / 2048
  have he : n = 3742+2048*t := by dsimp [t]; omega
  rw [he]; exact tail47 t

set_option maxHeartbeats 2000000 in
lemma tail48 (t : ℕ) : Has (3966+2048*t) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (3) (by omega) s0
  have s2 := prepend (2) (by omega) s1
  have s3 := prepend (123+64*t) (by omega) s2
  have s4 := prepend (1) (by omega) s3
  have s5 := prepend (1) (by omega) s4
  have u0 := terminal (5) (by omega)
  have u1 := prepend (5) (by omega) u0
  have u2 := prepend (19) (by omega) u1
  have u3 := prepend (2) (by omega) u2
  have u4 := prepend (1+1*t) (by omega) u3
  have u5 := prepend (2) (by omega) u4
  have u6 := prepend (4) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (5) (by omega) u7
  have u9 := prepend (30+16*t) (by omega) u8
  have u10 := prepend (1) (by omega) u9
  have u11 := prepend (3) (by omega) u10
  exact from_chains (n := (3966+2048*t)) (k := (1991+1024*t)) s5 u11 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma init48_0 : Has 1918 := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (1) (by omega) s0
  have s2 := prepend (1) (by omega) s1
  have s3 := prepend (5) (by omega) s2
  have s4 := prepend (49) (by omega) s3
  have u0 := terminal (18) (by omega)
  have u1 := prepend (1) (by omega) u0
  have u2 := prepend (1) (by omega) u1
  have u3 := prepend (4) (by omega) u2
  have u4 := prepend (1) (by omega) u3
  have u5 := prepend (1) (by omega) u4
  have u6 := prepend (1) (by omega) u5
  have u7 := prepend (1) (by omega) u6
  have u8 := prepend (1) (by omega) u7
  have u9 := prepend (2418) (by omega) u8
  exact from_chains (n := 1918) (k := 39) s4 u9 (by ring) (by ring) (by ring) (by ring) (by decide)

lemma family48 (n : ℕ) (hn : 71 ≤ n) (hr : n % 2048 = 1918) : Has n := by
  by_cases h0 : n = 1918
  · rw [h0]; exact init48_0
  let t := (n - 3966) / 2048
  have he : n = 3966+2048*t := by dsimp [t]; omega
  rw [he]; exact tail48 t

end A336344EvenFamilies

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2.H2 := by
  intro n hn hx
  obtain ⟨w,hw,he⟩ := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A336344EvenFamilies.family0 n hn he
  · exact A336344EvenFamilies.family1 n hn he
  · exact A336344EvenFamilies.family2 n hn he
  · exact A336344EvenFamilies.family3 n hn he
  · exact A336344EvenFamilies.family4 n hn he
  · exact A336344EvenFamilies.family5 n hn he
  · exact A336344EvenFamilies.family6 n hn he
  · exact A336344EvenFamilies.family7 n hn he
  · exact A336344EvenFamilies.family8 n hn he
  · exact A336344EvenFamilies.family9 n hn he
  · exact A336344EvenFamilies.family10 n hn he
  · exact A336344EvenFamilies.family11 n hn he
  · exact A336344EvenFamilies.family12 n hn he
  · exact A336344EvenFamilies.family13 n hn he
  · exact A336344EvenFamilies.family14 n hn he
  · exact A336344EvenFamilies.family15 n hn he
  · exact A336344EvenFamilies.family16 n hn he
  · exact A336344EvenFamilies.family17 n hn he
  · exact A336344EvenFamilies.family18 n hn he
  · exact A336344EvenFamilies.family19 n hn he
  · exact A336344EvenFamilies.family20 n hn he
  · exact A336344EvenFamilies.family21 n hn he
  · exact A336344EvenFamilies.family22 n hn he
  · exact A336344EvenFamilies.family23 n hn he
  · exact A336344EvenFamilies.family24 n hn he
  · exact A336344EvenFamilies.family25 n hn he
  · exact A336344EvenFamilies.family26 n hn he
  · exact A336344EvenFamilies.family27 n hn he
  · exact A336344EvenFamilies.family28 n hn he
  · exact A336344EvenFamilies.family29 n hn he
  · exact A336344EvenFamilies.family30 n hn he
  · exact A336344EvenFamilies.family31 n hn he
  · exact A336344EvenFamilies.family32 n hn he
  · exact A336344EvenFamilies.family33 n hn he
  · exact A336344EvenFamilies.family34 n hn he
  · exact A336344EvenFamilies.family35 n hn he
  · exact A336344EvenFamilies.family36 n hn he
  · exact A336344EvenFamilies.family37 n hn he
  · exact A336344EvenFamilies.family38 n hn he
  · exact A336344EvenFamilies.family39 n hn he
  · exact A336344EvenFamilies.family40 n hn he
  · exact A336344EvenFamilies.family41 n hn he
  · exact A336344EvenFamilies.family42 n hn he
  · exact A336344EvenFamilies.family43 n hn he
  · exact A336344EvenFamilies.family44 n hn he
  · exact A336344EvenFamilies.family45 n hn he
  · exact A336344EvenFamilies.family46 n hn he
  · exact A336344EvenFamilies.family47 n hn he
  · exact A336344EvenFamilies.family48 n hn he
