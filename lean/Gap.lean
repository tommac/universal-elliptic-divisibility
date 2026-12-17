module
public import Universal

/-! Arithmetic of proper quotients for the exact local depth formula.
Here n is a positive index, g the number determined by those depths,
and k its complementary divisor n/g. No curve is required. -/
@[expose] public section
namespace EDSBridge

variable {n g k p q m : ℕ}

/-- The arithmetic hypothesis on the common divisor. -/
def HasDepth (n g : ℕ) : Prop :=
  g ≠ 0 ∧ ∀ p : ℕ, p.Prime → g.factorization p = depth p n

theorem HasDepth.dvd (h : HasDepth n g) (hn : n ≠ 0) : g ∣ n :=
  (Nat.factorization_prime_le_iff_dvd h.1 hn).mp fun p hp =>
    (h.2 p hp).trans_le (depth_le _ _)

theorem HasDepth.covers (h : HasDepth n g) (hp : p.Prime) (hd : p ∣ g) : Covers p n := by
  classical
  have hv := hp.factorization_pos_of_dvd h.1 hd
  rw [h.2 p hp] at hv
  by_contra hc
  simp [depth, hc] at hv

theorem HasDepth.retains (h : HasDepth n g) (hn : n ≠ 0) (hk : n = g*k)
    (hp : p.Prime) (hc : Covers p n) (he : p = 2 → 8 ∣ n) : ¬p ∣ k := by
  classical
  intro hd
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hn : g*k ≠ 0)
  have hv := hp.factorization_pos_of_dvd hk0 hd
  have ha : n.factorization p = g.factorization p + k.factorization p := by
    rw [hk, Nat.factorization_mul h.1 hk0, Finsupp.add_apply]
  have hx : ¬(p = 2 ∧ n.factorization 2 = 2) := by
    rintro ⟨rfl, hh⟩
    have := (eight_dvd_iff hn).mp (he rfl)
    omega
  rw [h.2 p hp, depth, ite_eq_left hc, ite_eq_right hx] at ha
  omega

/-- An interval of length L includes a multiple of every m between 1 and L.
Use the last multiple no greater than the upper endpoint. -/
theorem Covers.short (hc : Covers p n) (hp : p.Prime) (hm : 0 < m)
    (hl : m ≤ 2 * Nat.sqrt (4*p) + 1) : m ∣ n := by
  have hs : Nat.sqrt (4*p) < p+1 := Nat.sqrt_lt'.mpr (by
    have := hp.two_le
    nlinarith)
  have hmod := Nat.mod_add_div (upper p) m
  have hb := Nat.mod_lt (upper p) hm
  refine dvd_trans (dvd_mul_right m (upper p / m)) (hc _ ?_)
  unfold HasseOrder upper at *
  omega

/-- In the small-prime range, the initial forced segment overlaps the
Hasse interval, so every positive integer through the upper endpoint divides n. -/
theorem Covers.prefix (hc : Covers p n) (hp : p.Prime) (hb : p ≤ 23)
    (hm : 0 < m) (hl : m ≤ upper p) : m ∣ n := by
  by_cases hh : m ≤ 2 * Nat.sqrt (4*p) + 1
  · exact hc.short hp hm hh
  apply hc m
  refine ⟨hm, hl, ?_⟩
  have h : p ≤ 3 * Nat.sqrt (4*p) + 1 := by
    have hlt := Nat.lt_succ_sqrt' (4*p)
    have := hp.two_le
    by_contra! hbad
    have hle : 3 * (Nat.sqrt (4*p) + 1) ≤ p+1 := by omega
    have hs := Nat.pow_le_pow_left hle 2
    nlinarith
  omega

theorem Covers.down (hc : Covers p n) (hp : p.Prime) (hb : p ≤ 23) (hq : q ≤ p) :
    Covers q n :=
  fun _ hm => hc.prefix hp hb hm.1 (hm.2.1.trans (upper_monotone hq))

theorem HasDepth.sixty (h : HasDepth n g) (hg : 1 < g) : 60 ∣ n := by
  obtain ⟨p, hp, hd, _⟩ := largestPrime_exists hg
  have hc := h.covers hp hd
  have hs : 2 ≤ Nat.sqrt (4*p) := Nat.le_sqrt'.mpr (by have := hp.two_le; omega)
  have h3 : 3 ∣ n := hc.short hp (by decide) (by omega)
  have h4 : 4 ∣ n := hc.short hp (by decide) (by omega)
  have h5 : 5 ∣ n := hc.short hp (by decide) (by omega)
  omega

theorem upper_three : upper 3 = 7 := by
  unfold upper
  rw [← (show 3 = Nat.sqrt (4*3) from Nat.eq_sqrt'.mpr (by decide))]

theorem upper_five : upper 5 = 10 := by
  unfold upper
  rw [← (show 4 = Nat.sqrt (4*5) from Nat.eq_sqrt'.mpr (by decide))]

theorem upper_seven : upper 7 = 13 := by
  unfold upper
  rw [← (show 5 = Nat.sqrt (4*7) from Nat.eq_sqrt'.mpr (by decide))]

theorem HasDepth.fifteen (h : HasDepth n g) (hg : 1 < g) (hk : n = g*k)
    (h7 : ¬7 ∣ n) : 15 ∣ k := by
  have h60 := h.sixty hg
  have h3 : 3 ∣ k := (Nat.prime_three.dvd_mul.mp (show 3 ∣ g*k by omega)).resolve_left
    (fun hd => h7 ((h.covers Nat.prime_three hd).prefix Nat.prime_three (by decide)
      (by decide) (by rw [upper_three])))
  have h5 : 5 ∣ k := (Nat.prime_five.dvd_mul.mp (show 5 ∣ g*k by omega)).resolve_left
    (fun hd => h7 ((h.covers Nat.prime_five hd).prefix Nat.prime_five (by decide)
      (by decide) (by rw [upper_five]; decide)))
  omega

theorem HasDepth.retains_five (h : HasDepth n g) (hn : n ≠ 0) (hk : n = g*k)
    (h5 : Covers 5 n) : ¬2 ∣ k ∧ ¬3 ∣ k ∧ ¬5 ∣ k := by
  have h8 : 8 ∣ n := h5.prefix Nat.prime_five (by decide) (by decide) (by rw [upper_five]; decide)
  exact ⟨h.retains hn hk Nat.prime_two (h5.down Nat.prime_five (by decide) (by decide)) (fun _ => h8),
    h.retains hn hk Nat.prime_three (h5.down Nat.prime_five (by decide) (by decide)) (by simp),
    h.retains hn hk Nat.prime_five h5 (by simp)⟩

theorem HasDepth.quotient_cases (h : HasDepth n g) (hn : n ≠ 0) (hg : 1 < g)
    (hk : n = g*k) : k = 1 ∨ k = 7 ∨ 11 ≤ k := by
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hn : g*k ≠ 0)
  by_cases h7 : 7 ∣ n
  · rcases Nat.prime_seven.dvd_mul.mp (hk ▸ h7 : 7 ∣ g*k) with hd | hd
    · have hc := h.covers Nat.prime_seven hd
      obtain ⟨h2, h3, h5⟩ := h.retains_five hn hk (hc.down Nat.prime_seven (by decide) (by decide))
      have h7k := h.retains hn hk Nat.prime_seven hc (by simp)
      by_cases hle : k ≤ 10
      · have hb : ∀ t : ℕ, t < 11 → ¬2 ∣ t → ¬3 ∣ t → ¬5 ∣ t → ¬7 ∣ t → t = 1 := by decide
        exact Or.inl (hb k (by omega) h2 h3 h5 h7k)
      · omega
    · omega
  · have := h.fifteen hg hk h7
    omega

theorem seven_gap (h : HasDepth n g) (hn : 7 ≤ n) (hproper : g ≠ n) : 7*g ≤ n := by
  by_cases hg : 1 < g
  · obtain ⟨k, hk⟩ := h.dvd (by omega)
    have hk7 : 7 ≤ k := by
      rcases h.quotient_cases (by omega) hg hk with rfl | h | h
      · simp at hk
        omega
      · omega
      · omega
    rw [mul_comm, hk]
    exact Nat.mul_le_mul_left _ hk7
  · omega

/-- Losing p in the quotient rules out all q in g whose forced initial
segment reaches the endpoint at p and the dyadic threshold. -/
theorem HasDepth.missing_interval (h : HasDepth n g) (hn : n ≠ 0) (hk : n = g*k)
    (hp : p.Prime) (hd : p ∣ k) (hq : q.Prime) (hg : q ∣ g) :
    2 * Nat.sqrt (4*q) + 1 < max 8 (upper p) := by
  by_contra! hmax
  obtain ⟨h8, hu⟩ := max_le_iff.mp hmax
  have hc := h.covers hq hg
  have hcp : Covers p n := fun _ hm => hc.short hq hm.1 (hm.2.1.trans hu)
  exact h.retains hn hk hp hcp (fun _ => hc.short hq (by decide) h8) hd

theorem HasDepth.support_bound (h : HasDepth n g) (hn : n ≠ 0) (hk : n = g*k)
    (hk1 : 1 < k) (hq : q.Prime) (hg : q ∣ g) :
    16*q < (max 8 (upper k))^2 := by
  obtain ⟨p, hp, hd, _⟩ := largestPrime_exists hk1
  have hm := h.missing_interval hn hk hp hd hq hg
  have hu := upper_monotone (Nat.le_of_dvd (by omega : 0 < k) hd)
  have hle : 2 * (Nat.sqrt (4*q) + 1) ≤ max 8 (upper k) := by omega
  have hs := Nat.pow_le_pow_left hle 2
  have hlt := Nat.lt_succ_sqrt' (4*q)
  nlinarith

theorem Covers.five_iff : Covers 5 n ↔ 2520 ∣ n := by
  constructor
  · intro hc
    have h8 : 8 ∣ n := hc.prefix Nat.prime_five (by decide) (by decide) (by rw [upper_five]; decide)
    have h9 : 9 ∣ n := hc.prefix Nat.prime_five (by decide) (by decide) (by rw [upper_five]; decide)
    have h5 := covers_prime Nat.prime_five hc
    have h7 : 7 ∣ n := hc.prefix Nat.prime_five (by decide) (by decide) (by rw [upper_five]; decide)
    omega
  · intro hd m hm
    have hall : ∀ t : ℕ, t < 11 → 0 < t → t ∣ 2520 := by decide
    have hu := hm.2.1
    rw [upper_five] at hu
    exact dvd_trans (hall m (by omega) hm.1) hd

theorem HasDepth.seven_necessary (h : HasDepth n g) (hg : 1 < g) (he : n = g*7) :
    2520 ∣ n ∧ ¬49 ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 7 := by
  have hn : n ≠ 0 := by omega
  have h60 := h.sixty hg
  have h5 : 5 ∣ g := by omega
  refine ⟨Covers.five_iff.mp (h.covers Nat.prime_five h5), ?_, ?_⟩
  · intro h49
    have hd : 7 ∣ g := by omega
    exact h.retains hn he Nat.prime_seven (h.covers Nat.prime_seven hd) (by simp) (dvd_refl _)
  · intro q hq hd
    rcases hq.dvd_mul.mp (he ▸ hd : q ∣ g*7) with hgq | h7
    · have hm := h.missing_interval hn he Nat.prime_seven (dvd_refl _) hq hgq
      rw [upper_seven] at hm
      have hs := Nat.lt_succ_sqrt' (4*q)
      rw [Nat.succ_eq_add_one] at hs
      have hle : Nat.sqrt (4*q) + 1 ≤ 6 := by omega
      have ht := Nat.pow_le_pow_left hle 2
      have hq9 : q < 9 := by omega
      exact (show ∀ t : ℕ, t < 9 → t.Prime → t ≤ 7 from by decide) q hq9 hq
    · exact Nat.le_of_dvd (by decide) h7

theorem HasDepth.seven_sufficient (h : HasDepth n g) (hn : n ≠ 0)
    (hd : 2520 ∣ n) (h49 : ¬49 ∣ n) (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 7) :
    n = g * 7 := by
  obtain ⟨k, hk⟩ := h.dvd hn
  have h7g : ¬7 ∣ g := by
    intro hg
    have hc := h.covers Nat.prime_seven hg
    have h11 : 11 ∣ n := hc.prefix Nat.prime_seven (by decide) (by decide)
      (by rw [upper_seven]; decide)
    have := hs 11 (by decide) h11
    omega
  have h7k := (Nat.prime_seven.dvd_mul.mp (show 7 ∣ g*k by omega)).resolve_left h7g
  obtain ⟨h2, h3, h5⟩ := h.retains_five hn hk (Covers.five_iff.mpr hd)
  obtain ⟨u, hu⟩ := h7k
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hn : g*k ≠ 0)
  have hu1 : u = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqu, _⟩ := largestPrime_exists (show 1 < u by omega)
    have hqk : q ∣ k := dvd_trans hqu (hu ▸ dvd_mul_left u 7)
    have hqn : q ∣ n := dvd_trans hqk (hk ▸ dvd_mul_left k g)
    have hq7 := hs q hq hqn
    have hp : ∀ t : ℕ, t < 8 → t.Prime → t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by decide
    rcases hp q (by omega) hq with rfl | rfl | rfl | rfl
    · exact h2 hqk
    · exact h3 hqk
    · exact h5 hqk
    · have h49k : 49 ∣ k := by omega
      exact h49 (dvd_trans h49k (hk ▸ dvd_mul_left k g))
  rw [hu1, mul_one] at hu
  rwa [hu] at hk

theorem seven_eq_iff (h : HasDepth n g) (hn : n ≠ 0) :
    n = 7*g ↔ n = 7 ∨ (2520 ∣ n ∧ ¬49 ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 7) := by
  rw [mul_comm]
  constructor
  · intro he
    by_cases hg : 1 < g
    · exact Or.inr (h.seven_necessary hg he)
    · left
      omega
  · rintro (rfl | ⟨hd, h49, hs⟩)
    · have hg := h.1
      by_cases hgt : 1 < g
      · have := h.sixty hgt
        omega
      · omega
    · exact h.seven_sufficient hn hd h49 hs

end EDSBridge
