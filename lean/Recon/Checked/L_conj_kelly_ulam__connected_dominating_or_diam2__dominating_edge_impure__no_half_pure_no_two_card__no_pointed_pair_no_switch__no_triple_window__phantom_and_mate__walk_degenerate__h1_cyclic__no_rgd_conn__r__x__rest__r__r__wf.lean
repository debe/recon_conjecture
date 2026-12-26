import Mathlib
import Recon.Statements.S_found_matching_twist_normal_form
import Recon.Checked.L_found_matching_twist_normal_form
import Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__wf

namespace Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__wf


open SimpleGraph

variable {V : Type*}

/-- Weight of the sequence `a, l` (product of `c` over consecutive pairs). -/
def wt (c : V → V → ℤ) : V → List V → ℤ
  | _, [] => 1
  | a, b :: l => c a b * wt c b l

/-- Last vertex of the sequence `a, l`. -/
def lst : V → List V → V
  | a, [] => a
  | _, b :: l => lst b l

lemma wt_nil (c : V → V → ℤ) (a : V) : wt c a [] = 1 := rfl
lemma wt_cons (c : V → V → ℤ) (a b : V) (l : List V) : wt c a (b :: l) = c a b * wt c b l := rfl
lemma lst_nil (a : V) : lst a ([] : List V) = a := rfl
lemma lst_cons (a b : V) (l : List V) : lst a (b :: l) = lst b l := rfl

lemma lst_append (a : V) (l₁ l₂ : List V) : lst a (l₁ ++ l₂) = lst (lst a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

lemma wt_append (c : V → V → ℤ) (a : V) (l₁ l₂ : List V) :
    wt c a (l₁ ++ l₂) = wt c a l₁ * wt c (lst a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rw [List.nil_append, wt_nil, lst_nil, one_mul]
  | cons b l ih => rw [List.cons_append, wt_cons, ih b, wt_cons, lst_cons, mul_assoc]

lemma wt_mul (q c : V → V → ℤ) (a : V) (l : List V) :
    wt (fun x y => q x y * c x y) a l = wt q a l * wt c a l := by
  induction l generalizing a with
  | nil => rw [wt_nil, wt_nil, wt_nil, one_mul]
  | cons b l ih => rw [wt_cons, wt_cons, wt_cons, ih b]; ring

lemma wt_sign (q : V → V → ℤ) (hq : ∀ a b, q a b = 1 ∨ q a b = -1) (a : V) (l : List V) :
    wt q a l = 1 ∨ wt q a l = -1 := by
  induction l generalizing a with
  | nil => left; rfl
  | cons b l ih =>
    rw [wt_cons]
    rcases hq a b with h | h <;> rcases ih b with h' | h' <;> rw [h, h'] <;> norm_num

lemma lst_mem (a : V) (l : List V) (hl : l ≠ []) : lst a l ∈ l := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    rw [lst_cons]
    by_cases h : l = []
    · subst h; rw [lst_nil]; exact List.mem_singleton_self b
    · exact List.mem_cons_of_mem _ (ih b h)

/-- All lists of length `k`. -/
def seqs (V : Type*) [Fintype V] [DecidableEq V] : ℕ → Finset (List V)
  | 0 => {[]}
  | k + 1 => (Finset.univ ×ˢ seqs V k).image (fun p : V × List V => p.1 :: p.2)

lemma mem_seqs [Fintype V] [DecidableEq V] (k : ℕ) (l : List V) :
    l ∈ seqs V k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [seqs]
  | succ k ih =>
    simp only [seqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a, l', hl', rfl⟩
      simp [(ih l').mp hl']
    · intro h
      cases l with
      | nil => simp at h
      | cons a l' => exact ⟨a, l', (ih l').mpr (by simpa using h), rfl⟩

lemma sum_seqs_succ [Fintype V] [DecidableEq V] (k : ℕ) (f : List V → ℤ) :
    ∑ l ∈ seqs V (k + 1), f l = ∑ y : V, ∑ l ∈ seqs V k, f (y :: l) := by
  have e : seqs V (k + 1) = (Finset.univ ×ˢ seqs V k).image (fun p : V × List V => p.1 :: p.2) := rfl
  rw [e, Finset.sum_image, Finset.sum_product]
  rintro ⟨a, l⟩ _ ⟨b, l'⟩ _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

/-- Matrix powers as sums over sequences. -/
lemma pow_eq_sum [Fintype V] [DecidableEq V] (B : Matrix V V ℤ) (k : ℕ) (u v : V) :
    (B ^ k) u v = ∑ l ∈ seqs V k, if lst u l = v then wt (fun a b => B a b) u l else 0 := by
  induction k generalizing u with
  | zero =>
    have e : seqs V 0 = {[]} := rfl
    rw [e, Finset.sum_singleton, lst_nil, wt_nil, pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_seqs_succ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lst_cons, wt_cons]
    split_ifs <;> simp

/-- A closed sequence of length `k` with `q`-weight `-1` and nonzero `c`-weight. -/
def Bad (q c : V → V → ℤ) (k : ℕ) : Prop :=
  ∃ (i : V) (l : List V), l.length = k ∧ lst i l = i ∧ wt q i l = -1 ∧ wt c i l ≠ 0

lemma exists_dup (l : List V) (h : ¬ l.Nodup) :
    ∃ (x : V) (s t u : List V), l = s ++ x :: (t ++ x :: u) := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨t, u, rfl⟩ := List.append_of_mem ha
      exact ⟨a, [], t, u, rfl⟩
    · have hn : ¬ l.Nodup := fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩)
      obtain ⟨x, s, t, u, rfl⟩ := ih hn
      exact ⟨x, a :: s, t, u, rfl⟩

/-- A bad sequence of least length has no repeated vertex. -/
lemma nodup_of_min (q c : V → V → ℤ) (hq : ∀ a b, q a b = 1 ∨ q a b = -1) (k : ℕ)
    (hmin : ∀ k', k' < k → ¬ Bad q c k') (i : V) (l : List V) (hlen : l.length = k)
    (hcl : lst i l = i) (hodd : wt q i l = -1) (hne : wt c i l ≠ 0) : l.Nodup := by
  by_contra hnd
  obtain ⟨x, s, t, u, rfl⟩ := exists_dup l hnd
  have e1 : s ++ x :: (t ++ x :: u) = (s ++ [x]) ++ ((t ++ [x]) ++ u) := by simp
  have hx1 : lst i (s ++ [x]) = x := by rw [lst_append]; rfl
  have hx2 : lst x (t ++ [x]) = x := by rw [lst_append]; rfl
  have hw : ∀ w : V → V → ℤ, wt w i (s ++ x :: (t ++ x :: u))
      = wt w x (t ++ [x]) * wt w i ((s ++ [x]) ++ u) := by
    intro w
    rw [e1, wt_append w i (s ++ [x]) ((t ++ [x]) ++ u), hx1, wt_append w x (t ++ [x]) u, hx2,
      wt_append w i (s ++ [x]) u, hx1]
    ring
  have hcl' : lst i ((s ++ [x]) ++ u) = i := by
    rw [e1, lst_append i (s ++ [x]) ((t ++ [x]) ++ u), hx1, lst_append x (t ++ [x]) u, hx2] at hcl
    rw [lst_append i (s ++ [x]) u, hx1]
    exact hcl
  have hlen1 : (t ++ [x]).length < k := by
    rw [← hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hlen2 : ((s ++ [x]) ++ u).length < k := by
    rw [← hlen]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hw] at hodd hne
  have n1 := left_ne_zero_of_mul hne
  have n2 := right_ne_zero_of_mul hne
  rcases wt_sign q hq x (t ++ [x]) with h | h
  · rw [h, one_mul] at hodd
    exact hmin _ hlen2 ⟨i, _, rfl, hcl', hodd, n2⟩
  · exact hmin _ hlen1 ⟨x, _, rfl, hx2, h, n1⟩

/-- Product of `w` over the darts of a walk. -/
def dp {M : SimpleGraph V} (w : V → V → ℤ) {a b : V} (p : M.Walk a b) : ℤ :=
  (p.darts.map (fun d => w d.fst d.snd)).prod

lemma dp_nil {M : SimpleGraph V} (w : V → V → ℤ) (a : V) : dp w (Walk.nil : M.Walk a a) = 1 := rfl

lemma dp_cons {M : SimpleGraph V} (w : V → V → ℤ) {a b e : V} (h : M.Adj a b) (p : M.Walk b e) :
    dp w (Walk.cons h p) = w a b * dp w p := by
  unfold dp
  rw [Walk.darts_cons, List.map_cons, List.prod_cons]

lemma dp_append {M : SimpleGraph V} (w : V → V → ℤ) {a b e : V} (p : M.Walk a b)
    (p' : M.Walk b e) : dp w (p.append p') = dp w p * dp w p' := by
  unfold dp
  rw [Walk.darts_append, List.map_append, List.prod_append]

lemma dp_reverse {M : SimpleGraph V} (w : V → V → ℤ) (hw : ∀ a b, w a b = w b a) {a b : V}
    (p : M.Walk a b) : dp w p.reverse = dp w p := by
  unfold dp
  rw [Walk.darts_reverse, List.map_reverse, List.prod_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  exact hw _ _

lemma dp_ne_zero {M : SimpleGraph V} (w : V → V → ℤ) (hw : ∀ a b, M.Adj a b → w a b ≠ 0) {a b : V}
    (p : M.Walk a b) : dp w p ≠ 0 := by
  induction p with
  | nil => rw [dp_nil]; exact one_ne_zero
  | cons h p ih => rw [dp_cons]; exact mul_ne_zero (hw _ _ h) ih

lemma dp_rotate [DecidableEq V] {M : SimpleGraph V} (w : V → V → ℤ) {a : V} (p : M.Walk a a)
    (u : V) (h : u ∈ p.support) : dp w (p.rotate u h) = dp w p := by
  unfold dp
  exact ((Walk.rotate_darts p u h).perm.map _).prod_eq

/-- The support of a walk, as a sequence. -/
lemma wt_support {M : SimpleGraph V} (w : V → V → ℤ) {a b : V} (p : M.Walk a b) :
    wt w a p.support.tail = dp w p ∧ lst a p.support.tail = b := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | @cons u v x h p ih =>
    have e : (Walk.cons h p).support.tail = v :: p.support.tail := by
      rw [Walk.support_cons, List.tail_cons]
      exact (Walk.cons_tail_support p).symm
    rw [e, wt_cons, lst_cons, dp_cons, ih.1]
    exact ⟨rfl, ih.2⟩

/-- A sequence with nonzero weight and no stationary step is the support of a walk. -/
lemma toWalk (M : SimpleGraph V) (c σ : V → V → ℤ)
    (hM : ∀ a b, c a b ≠ 0 → a ≠ b → M.Adj a b ∧ c a b = σ a b) :
    ∀ (l : List V) (a e : V), lst a l = e → wt c a l ≠ 0 → (a :: l).IsChain (· ≠ ·) →
      ∃ p : M.Walk a e, p.support = a :: l ∧ dp σ p = wt c a l := by
  intro l
  induction l with
  | nil =>
    intro a e he _ _
    rw [lst_nil] at he
    subst he
    exact ⟨Walk.nil, rfl, rfl⟩
  | cons b l ih =>
    intro a e he hne hch
    rw [lst_cons] at he
    rw [wt_cons] at hne
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hadj, hσ⟩ := hM a b (left_ne_zero_of_mul hne) hch.1
    obtain ⟨p, hs, hd⟩ := ih b e he (right_ne_zero_of_mul hne) hch.2
    refine ⟨Walk.cons hadj p, ?_, ?_⟩
    · rw [Walk.support_cons, hs]
    · rw [dp_cons, hd, wt_cons, hσ]

/-- A closed sequence without repetition, of length at least 3 and nonzero weight, is a cycle. -/
lemma toCycle (M : SimpleGraph V) (c σ : V → V → ℤ)
    (hM : ∀ a b, c a b ≠ 0 → a ≠ b → M.Adj a b ∧ c a b = σ a b)
    (i : V) (l : List V) (hlen : 3 ≤ l.length) (hcl : lst i l = i) (hnd : l.Nodup)
    (hne : wt c i l ≠ 0) :
    ∃ p : M.Walk i i, p.IsCycle ∧ p.length = l.length ∧ p.support = i :: l ∧
      dp σ p = wt c i l := by
  have hch : (i :: l).IsChain (· ≠ ·) := by
    cases l with
    | nil => simp at hlen
    | cons b l' =>
      have hl' : l' ≠ [] := by
        rintro rfl
        simp at hlen
      have hib : i ≠ b := by
        intro h
        have hm := lst_mem b l' hl'
        rw [lst_cons] at hcl
        rw [hcl, h] at hm
        exact (List.nodup_cons.mp hnd).1 hm
      exact List.isChain_cons_cons.mpr ⟨hib, List.Pairwise.isChain hnd⟩
  obtain ⟨p, hs, hd⟩ := toWalk M c σ hM l i i hcl hne hch
  have hpl : p.length = l.length := by
    have := p.length_support
    rw [hs, List.length_cons] at this
    omega
  refine ⟨p, ?_, hpl, hs, hd⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil p (Walk.not_nil_iff_lt_length.mpr (by omega)),
    hs, List.tail_cons]
  exact hnd

lemma dp_sign {M : SimpleGraph V} (q : V → V → ℤ) (hq : ∀ a b, q a b = 1 ∨ q a b = -1) {a b : V}
    (p : M.Walk a b) : dp q p = 1 ∨ dp q p = -1 := by
  rw [← (wt_support q p).1]
  exact wt_sign q hq a _

/-- A closed walk with `q`-product `-1` is a bad sequence of its length. -/
lemma bad_of_walk {M : SimpleGraph V} (c q : V → V → ℤ) (hc : ∀ a b, M.Adj a b → c a b ≠ 0)
    {r : V} (W : M.Walk r r) (h : dp q W = -1) : Bad q c W.length := by
  refine ⟨r, W.support.tail, ?_, (wt_support q W).2, (wt_support q W).1.trans h, ?_⟩
  · have := W.length_support
    rw [List.length_tail, this]
    omega
  · rw [(wt_support c W).1]
    exact dp_ne_zero c hc W

/-- **Sign-count core (shape form).**  Assume the `q`-twisted matrix has the same diagonal
of every power.  If `ℓ` is the least length of a bad sequence, then there is a cycle `p` of `M`
of length `ℓ` with `q`-product `-1` such that EVERY vertex of `p` lies on two cycles of length
`ℓ`, both with `q`-product `-1`, with different `σ`-products. -/
theorem least_bad_shape [Fintype V] [DecidableEq V] (M : SimpleGraph V) (c q σ : V → V → ℤ)
    (hq : ∀ a b, q a b = 1 ∨ q a b = -1) (hqs : ∀ a b, q a b = q b a) (hqd : ∀ a, q a a = 1)
    (hM : ∀ a b, c a b ≠ 0 → a ≠ b → M.Adj a b ∧ c a b = σ a b)
    (htie : ∀ (k : ℕ) (i : V),
      ((Matrix.of fun a b => q a b * c a b) ^ k) i i = ((Matrix.of c) ^ k) i i)
    (ℓ : ℕ) (hbad : Bad q c ℓ) (hmin : ∀ k', k' < ℓ → ¬ Bad q c k') :
    ∃ (j : V) (p : M.Walk j j), p.IsCycle ∧ p.length = ℓ ∧ dp q p = -1 ∧ ∀ v ∈ p.support,
      ∃ (a b : M.Walk v v), a.IsCycle ∧ b.IsCycle ∧ a.length = ℓ ∧ b.length = ℓ ∧
        dp q a = -1 ∧ dp q b = -1 ∧ dp σ a ≠ dp σ b := by
  classical
  obtain ⟨j, m, hlenm, hclm, hoddm, hnem⟩ := hbad
  have hndm := nodup_of_min q c hq ℓ hmin j m hlenm hclm hoddm hnem
  have h3 : 3 ≤ ℓ := by
    rcases m with _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · rw [wt_nil] at hoddm
      norm_num at hoddm
    · change b = j at hclm
      subst hclm
      change q b b * 1 = -1 at hoddm
      rw [hqd] at hoddm
      norm_num at hoddm
    · change d = j at hclm
      subst hclm
      change q d b * (q b d * 1) = -1 at hoddm
      rw [hqs b d] at hoddm
      rcases hq d b with h | h <;> rw [h] at hoddm <;> norm_num at hoddm
    · simp only [List.length_cons] at hlenm
      omega
  -- the least bad sequence is a cycle `pm`
  obtain ⟨pm, hpmc, hpml, hpms, -⟩ := toCycle M c σ hM j m (by omega) hclm hndm hnem
  have hsm : pm.support.tail = m := by rw [hpms, List.tail_cons]
  have hqpm : dp q pm = -1 := by
    rw [← (wt_support q pm).1, hsm]
    exact hoddm
  refine ⟨j, pm, hpmc, by omega, hqpm, fun i hi => ?_⟩
  -- suppose all `q`-odd cycles of length `ℓ` through the vertex `i` of `pm` had one `σ`-product
  by_contra hno
  have hpure : ∀ (a b : M.Walk i i), a.IsCycle → b.IsCycle → a.length = ℓ → b.length = ℓ →
      dp q a = -1 → dp q b = -1 → dp σ a = dp σ b := fun a b ha hb hla hlb hqa hqb =>
    by_contra fun hne => hno ⟨a, b, ha, hb, hla, hlb, hqa, hqb, hne⟩
  -- move the base point of `pm` to `i`
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = (pm.rotate i hi).support.tail := ⟨_, rfl⟩
  have hlen₀ : l₀.length = ℓ := by
    have h := (pm.rotate i hi).length_support
    rw [hl₀, List.length_tail, h, Walk.length_rotate]
    omega
  have hcl₀ : lst i l₀ = i := by
    rw [hl₀]
    exact (wt_support q (pm.rotate i hi)).2
  have hodd₀ : wt q i l₀ = -1 := by
    rw [hl₀, (wt_support q (pm.rotate i hi)).1, dp_rotate]
    exact hqpm
  have hne₀ : wt c i l₀ ≠ 0 := by
    rw [hl₀, (wt_support c (pm.rotate i hi)).1, dp_rotate, ← (wt_support c pm).1, hsm]
    exact hnem
  have hnd₀ := nodup_of_min q c hq ℓ hmin i l₀ hlen₀ hcl₀ hodd₀ hne₀
  have key : ∀ l : List V, l.length = ℓ → lst i l = i → wt q i l = -1 → wt c i l ≠ 0 →
      wt c i l = wt c i l₀ := by
    intro l hlen hcl hodd hne
    have hnd := nodup_of_min q c hq ℓ hmin i l hlen hcl hodd hne
    obtain ⟨p, hpc, hpl, hps, hpd⟩ := toCycle M c σ hM i l (by omega) hcl hnd hne
    obtain ⟨p₀, hpc₀, hpl₀, hps₀, hpd₀⟩ := toCycle M c σ hM i l₀ (by omega) hcl₀ hnd₀ hne₀
    have hqp : dp q p = -1 := by
      rw [← (wt_support q p).1, hps, List.tail_cons]
      exact hodd
    have hqp₀ : dp q p₀ = -1 := by
      rw [← (wt_support q p₀).1, hps₀, List.tail_cons]
      exact hodd₀
    rw [← hpd, ← hpd₀]
    exact hpure p p₀ hpc hpc₀ (by omega) (by omega) hqp hqp₀
  have hsum := htie ℓ i
  rw [pow_eq_sum, pow_eq_sum] at hsum
  simp only [Matrix.of_apply] at hsum
  have hterm : ∀ l ∈ seqs V ℓ,
      ((if lst i l = i then wt (fun a b => q a b * c a b) i l else 0) -
        (if lst i l = i then wt c i l else 0)) * wt c i l₀ ≤ 0 := by
    intro l hl
    rw [mem_seqs] at hl
    split_ifs with hcl
    · rw [wt_mul]
      rcases wt_sign q hq i l with h | h
      · rw [h]; simp
      · by_cases hz : wt c i l = 0
        · rw [hz]; simp
        · rw [h, key l hl hcl h hz]
          nlinarith [mul_self_nonneg (wt c i l₀)]
    · simp
  have hterm₀ : ((if lst i l₀ = i then wt (fun a b => q a b * c a b) i l₀ else 0) -
        (if lst i l₀ = i then wt c i l₀ else 0)) * wt c i l₀ < 0 := by
    split_ifs
    rw [wt_mul, hodd₀]
    nlinarith [mul_self_pos.mpr hne₀]
  have hlt : ∑ l ∈ seqs V ℓ, ((if lst i l = i then wt (fun a b => q a b * c a b) i l else 0) -
        (if lst i l = i then wt c i l else 0)) * wt c i l₀ < ∑ _l ∈ seqs V ℓ, (0 : ℤ) :=
    Finset.sum_lt_sum hterm ⟨l₀, (mem_seqs ℓ l₀).mpr hlen₀, hterm₀⟩
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, sub_self, zero_mul, Finset.sum_const_zero]
    at hlt
  exact lt_irrefl _ hlt

/-- **Sign-count core.**  If the `q`-twisted matrix has the same diagonal of every power, and
every cycle of `M` with `q`-product `-1` has a vertex `v` through which all cycles of that length
and `q`-product `-1` have the same `σ`-product, then no closed sequence of nonzero weight has
`q`-weight `-1`. -/
theorem no_bad [Fintype V] [DecidableEq V] (M : SimpleGraph V) (c q σ : V → V → ℤ)
    (hq : ∀ a b, q a b = 1 ∨ q a b = -1) (hqs : ∀ a b, q a b = q b a) (hqd : ∀ a, q a a = 1)
    (hM : ∀ a b, c a b ≠ 0 → a ≠ b → M.Adj a b ∧ c a b = σ a b)
    (hPM : ∀ (i : V) (p : M.Walk i i), p.IsCycle → dp q p = -1 → ∃ v ∈ p.support,
      ∀ (a b : M.Walk v v), a.IsCycle → b.IsCycle → a.length = p.length → b.length = p.length →
        dp q a = -1 → dp q b = -1 → dp σ a = dp σ b)
    (htie : ∀ (k : ℕ) (i : V),
      ((Matrix.of fun a b => q a b * c a b) ^ k) i i = ((Matrix.of c) ^ k) i i) :
    ∀ k, ¬ Bad q c k := by
  classical
  by_contra hex
  push Not at hex
  obtain ⟨j, p, hp, hpl, hqp, hall⟩ := least_bad_shape M c q σ hq hqs hqd hM htie
    (Nat.find hex) (Nat.find_spec hex) (fun k' h => Nat.find_min hex h)
  obtain ⟨v, hv, hpure⟩ := hPM j p hp hqp
  obtain ⟨a, b, ha, hb, hla, hlb, hqa, hqb, hne⟩ := hall v hv
  exact hne (hpure a b ha hb (hla.trans hpl.symm) (hlb.trans hpl.symm) hqa hqb)

/-- **Odd balance.**  If the `q`-twisted matrix has the same diagonal of every power, then for
every length `k` and every vertex `i` the closed sequences of length `k` at `i` with `q`-weight
`-1` have total `c`-weight zero. -/
theorem odd_balance [Fintype V] [DecidableEq V] (c q : V → V → ℤ)
    (hq : ∀ a b, q a b = 1 ∨ q a b = -1)
    (htie : ∀ (k : ℕ) (i : V),
      ((Matrix.of fun a b => q a b * c a b) ^ k) i i = ((Matrix.of c) ^ k) i i)
    (k : ℕ) (i : V) :
    ∑ l ∈ seqs V k, (if lst i l = i ∧ wt q i l = -1 then wt c i l else 0) = 0 := by
  have hsum := htie k i
  rw [pow_eq_sum, pow_eq_sum] at hsum
  simp only [Matrix.of_apply] at hsum
  have hterm : ∀ l ∈ seqs V k,
      (-2 : ℤ) * (if lst i l = i ∧ wt q i l = -1 then wt c i l else 0) =
        (if lst i l = i then wt (fun a b => q a b * c a b) i l else 0) -
          (if lst i l = i then wt c i l else 0) := by
    intro l _
    rw [wt_mul]
    by_cases hcl : lst i l = i
    · rcases wt_sign q hq i l with h | h
      · rw [h]
        simp only [hcl, true_and, ite_true]
        norm_num
      · rw [h]
        simp only [hcl, true_and, ite_true]
        ring
    · simp only [hcl, false_and, ite_false]
      norm_num
  have h2 : (-2 : ℤ) * ∑ l ∈ seqs V k,
      (if lst i l = i ∧ wt q i l = -1 then wt c i l else 0) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum, sub_self]
  linarith

/-- **Cut labels.**  If no closed sequence of nonzero weight has `q`-weight `-1`, then `q` is a
coboundary on `M`. -/
theorem labels_of_no_bad (M : SimpleGraph V) (c q : V → V → ℤ)
    (hq : ∀ a b, q a b = 1 ∨ q a b = -1) (hqs : ∀ a b, q a b = q b a)
    (hc : ∀ a b, M.Adj a b → c a b ≠ 0) (hnb : ∀ k, ¬ Bad q c k) :
    ∃ lab : V → Prop, ∀ x y, M.Adj x y → (q x y = -1 ↔ ¬ (lab x ↔ lab y)) := by
  classical
  have hsg : ∀ {a b : V} (p : M.Walk a b), dp q p = 1 ∨ dp q p = -1 := by
    intro a b p
    rw [← (wt_support q p).1]
    exact wt_sign q hq a _
  have hclosed : ∀ (r : V) (W : M.Walk r r), dp q W = 1 := by
    intro r W
    rcases hsg W with h | h
    · exact h
    · exfalso
      refine hnb _ ⟨r, W.support.tail, rfl, (wt_support q W).2, (wt_support q W).1.trans h, ?_⟩
      rw [(wt_support c W).1]
      exact dp_ne_zero c hc W
  have hsame : ∀ (r r' x : V), r = r' → ∀ (p : M.Walk r x) (p' : M.Walk r' x),
      dp q p = dp q p' := by
    rintro r _ x rfl p p'
    have h := hclosed r (p.append p'.reverse)
    rw [dp_append, dp_reverse q hqs] at h
    rcases hsg p with h1 | h1 <;> rcases hsg p' with h2 | h2 <;> rw [h1, h2] at h <;>
      rw [h1, h2] <;> norm_num at h
  have hroot : ∀ x, M.Reachable ((M.connectedComponentMk x).out) x := fun x =>
    ConnectedComponent.exact (Quot.out_eq (M.connectedComponentMk x))
  have hrootadj : ∀ x y, M.Adj x y →
      (M.connectedComponentMk x).out = (M.connectedComponentMk y).out := by
    intro x y h
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj h]
  refine ⟨fun x => dp q (hroot x).some = -1, ?_⟩
  intro x y hxy
  have e : dp q (hroot y).some = dp q (hroot x).some * q x y := by
    rw [hsame _ _ y (hrootadj x y hxy).symm (hroot y).some
      ((hroot x).some.append (Walk.cons hxy Walk.nil)), dp_append, dp_cons, dp_nil, mul_one]
  show q x y = -1 ↔ ¬ (dp q (hroot x).some = -1 ↔ dp q (hroot y).some = -1)
  rw [e]
  rcases hsg (hroot x).some with h1 | h1 <;> rcases hq x y with h2 | h2 <;> rw [h1, h2] <;>
    norm_num



/-! ## Part 2: matrix algebra on the antisymmetric part -/

variable {n : ℕ}

lemma pow_inv (A : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n ≃ Fin n)
    (hA : ∀ x y, A (τ x) (τ y) = A x y) (k : ℕ) (x y : Fin n) :
    (A ^ k) (τ x) (τ y) = (A ^ k) x y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih, hA]

/-- Symmetric part: the twist does not change `A^k (e_x + e_{τ x})`. -/
lemma sym_part (AG AK : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n ≃ Fin n) (hτ : ∀ x, τ (τ x) = x)
    (hG : ∀ x y, AG (τ x) (τ y) = AG x y)
    (hΔ : ∀ u x, AK u (τ x) - AG u (τ x) = -(AK u x - AG u x)) :
    ∀ (k : ℕ) (u x : Fin n),
      (AK ^ k) u x + (AK ^ k) u (τ x) = (AG ^ k) u x + (AG ^ k) u (τ x) := by
  intro k
  induction k with
  | zero => intro u x; rfl
  | succ k ih =>
    intro u x
    have hg : ∀ y, (AG ^ k) (τ y) x + (AG ^ k) (τ y) (τ x) = (AG ^ k) y x + (AG ^ k) y (τ x) := by
      intro y
      have h1 := pow_inv AG τ hG k y (τ x)
      rw [hτ] at h1
      have h2 := pow_inv AG τ hG k y x
      rw [h1, h2]; ring
    have hz : ∑ y, (AK u y - AG u y) * ((AG ^ k) y x + (AG ^ k) y (τ x)) = 0 := by
      have e : ∑ y, (AK u y - AG u y) * ((AG ^ k) y x + (AG ^ k) y (τ x))
          = ∑ y, (AK u (τ y) - AG u (τ y)) * ((AG ^ k) (τ y) x + (AG ^ k) (τ y) (τ x)) :=
        (Equiv.sum_comp τ (fun y => (AK u y - AG u y) * ((AG ^ k) y x + (AG ^ k) y (τ x)))).symm
      have e' : ∑ y, (AK u (τ y) - AG u (τ y)) * ((AG ^ k) (τ y) x + (AG ^ k) (τ y) (τ x))
          = - ∑ y, (AK u y - AG u y) * ((AG ^ k) y x + (AG ^ k) y (τ x)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hΔ, hg]; ring
      linarith
    have L : (AK ^ (k + 1)) u x + (AK ^ (k + 1)) u (τ x)
        = ∑ y, AK u y * ((AG ^ k) y x + (AG ^ k) y (τ x)) := by
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← ih y x]; ring
    have Rr : (AG ^ (k + 1)) u x + (AG ^ (k + 1)) u (τ x)
        = ∑ y, AG u y * ((AG ^ k) y x + (AG ^ k) y (τ x)) := by
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [L, Rr]
    simp only [sub_mul, Finset.sum_sub_distrib] at hz
    linarith

/-- The signed matrix of the antisymmetric part, indexed by all vertices, supported on the
representatives `i < τ i`. -/
def Bm (A : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n ≃ Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i < τ i ∧ j < τ j then A i j - A i (τ j) else 0

lemma Bm_apply (A : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n ≃ Fin n) (i j : Fin n) :
    Bm A τ i j = if i < τ i ∧ j < τ j then A i j - A i (τ j) else 0 := rfl

lemma sum_pairs (τ : Fin n ≃ Fin n) (hτ : ∀ x, τ (τ x) = x) (f : Fin n → ℤ)
    (hfix : ∀ y, τ y = y → f y = 0) :
    ∑ y, f y = ∑ y, if y < τ y then f y + f (τ y) else 0 := by
  have h1 : ∑ y, f y = ∑ y, ((if y < τ y then f y else 0) + (if τ y < y then f y else 0)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy y (τ y) with h | h | h
    · simp [h, not_lt_of_gt h]
    · have h0 := hfix y h.symm
      rw [h0]; simp
    · simp [h, not_lt_of_gt h]
  have h2 : ∑ y, (if τ y < y then f y else 0) = ∑ y, (if y < τ y then f (τ y) else 0) := by
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hτ]
  rw [h1, Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- On representatives, `B^k` is the antisymmetric part of `A^k`. -/
lemma Bm_pow (A : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n ≃ Fin n) (hτ : ∀ x, τ (τ x) = x)
    (hA : ∀ x y, A (τ x) (τ y) = A x y) :
    ∀ (k : ℕ) (i j : Fin n), i < τ i → j < τ j →
      (Bm A τ ^ k) i j = (A ^ k) i j - (A ^ k) i (τ j) := by
  intro k
  induction k with
  | zero =>
    intro i j hi hj
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    have hne : i ≠ τ j := by
      intro h
      rw [h, hτ] at hi
      exact lt_asymm hi hj
    simp [hne]
  | succ k ih =>
    intro i j hi hj
    have hfix : ∀ y, τ y = y → (A ^ k) i y * A y j - (A ^ k) i y * A y (τ j) = 0 := by
      intro y hy
      have e : A y (τ j) = A y j := by
        have := hA y j
        rw [hy] at this
        exact this
      rw [e]; ring
    have hR : (A ^ (k + 1)) i j - (A ^ (k + 1)) i (τ j)
        = ∑ y, if y < τ y then ((A ^ k) i y * A y j - (A ^ k) i y * A y (τ j))
            + ((A ^ k) i (τ y) * A (τ y) j - (A ^ k) i (τ y) * A (τ y) (τ j)) else 0 := by
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact sum_pairs τ hτ (fun y => (A ^ k) i y * A y j - (A ^ k) i y * A y (τ j)) hfix
    rw [hR, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Bm_apply]
    by_cases hy : y < τ y
    · have e1 : A (τ y) j = A y (τ j) := by
        have := hA y (τ j)
        rw [hτ] at this
        exact this
      have e2 : A (τ y) (τ j) = A y j := hA y j
      simp only [hy, hj, and_self, ite_true]
      rw [ih i y hi hy, e1, e2]; ring
    · simp [hy]

lemma Bm_pow_nonrep (A : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n ≃ Fin n) (k : ℕ) (i j : Fin n)
    (hi : ¬ i < τ i) : (Bm A τ ^ (k + 1)) i j = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Bm_apply]
  simp [hi]


/-! ## Part 3: the closed-walk tie from the checked Hagos induction -/

open Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degree_corank_one in
/-- **(R_cl)**: identically card-aligned graphs have the same closed-walk counts at every
vertex. -/
lemma closed_tie {n : ℕ} (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (g : ∀ x, Recon.card G x ≃g Recon.card K x) (k : ℕ) (v : Fin n) :
    ((G.adjMatrix ℤ) ^ k) v v = ((K.adjMatrix ℤ) ^ k) v v := by
  have hgG := good (G.adjMatrix ℤ) (G.isSymm_adjMatrix)
  have hgK := good (K.adjMatrix ℤ) (K.isSymm_adjMatrix)
  have e1 : (fun k v => tr (del (K.adjMatrix ℤ) v) k) = (fun k v => tr (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v) k).1
  have e2 : (fun k v => WW (del (K.adjMatrix ℤ) v) k) = (fun k v => WW (del (G.adjMatrix ℤ) v) k) :=
    funext fun k => funext fun v => (card_tr G K v (g v) k).2
  rw [e1, e2] at hgK
  have hn' : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hH := hagos_induction hn' _ _ _ _ _ _ _ _ _ _ hgG hgK
  exact (hH k).2.2.1 v

/-! ## Part 4: Theorem WD (the signed closed-walk tie) and Theorem PM+ -/


/-- Integral H1 for the involution `τ` (verbatim from the frozen statements). -/
abbrev H1 (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  (∀ x : Fin n, τ (τ x) = x) ∧ (∀ x y : Fin n, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ w : ℕ → Fin n → ℤ, (∀ x : Fin n, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y : Fin n, Set.indicator (G.neighborSet x) (w k) y) → ∀ f : Fin n → ℤ, (∀ k : ℕ, ∑ x : Fin n, f x * w k x = 0) → (∀ j : ℕ, ∑ x : Fin n, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x : Fin n, f (τ x) = -f x)

/-- The matching graph of `τ`. -/
abbrev MG (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))

/-- The matching twist `G^Q`. -/
abbrev TW (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (Q : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin n) :=
  let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap (fun x : Fin n => min x (τ x))
  (G \ D) ⊔ (D \ G)

/-- The cut of `S` in the matching graph. -/
noncomputable abbrev CUTS (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  (MG G τ ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset

/-- **Condition PM+ (paper form; G-only).**  All cycles of the matching graph through a common
vertex and of equal length have the same sign, the sign of a cycle being the product over its
darts `(a, b)` of `+1` if `a ~ b` in `G` and `-1` otherwise (then `a ~ τ b`). -/
def PMplusCond (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  by classical exact (∀ (i : Fin n) (p q : (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).Walk i i), p.IsCycle → q.IsCycle → p.length = q.length → (p.darts.map (fun d => if G.Adj d.fst d.snd then (1 : ℤ) else -1)).prod = (q.darts.map (fun d => if G.Adj d.fst d.snd then (1 : ℤ) else -1)).prod)

/-- **Condition PM+ (sharp form; G-only).**  Every cycle of the matching graph passes through a
vertex `v` such that all cycles through `v` of the length of that cycle have the same sign.
Equivalently: no cycle `Z` has every vertex on a cycle of length `|Z|` and sign opposite to `Z`. -/
def PMpureCond (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  by classical exact (∀ (i : Fin n) (p : (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).Walk i i), p.IsCycle → ∃ v ∈ p.support, ∀ (a b : (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).Walk v v), a.IsCycle → b.IsCycle → a.length = p.length → b.length = p.length → (a.darts.map (fun d => if G.Adj d.fst d.snd then (1 : ℤ) else -1)).prod = (b.darts.map (fun d => if G.Adj d.fst d.snd then (1 : ℤ) else -1)).prod)

/-- The paper form implies the sharp form (take the base vertex of the cycle). -/
theorem pure_of_pmplus (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h : PMplusCond G τ) :
    PMpureCond G τ :=
  fun i p _ => ⟨i, p.start_mem_support, fun a b ha hb hla hlb => h i a b ha hb (hla.trans hlb.symm)⟩

/-- An acyclic matching graph satisfies both conditions vacuously (the checked forest case). -/
theorem pmplus_of_acyclic (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (h : (MG G τ).IsAcyclic) : PMplusCond G τ :=
  fun _ p _ hp _ _ => absurd hp (h p)

/-- **Condition WD (walk-diagonal rigidity; G-only).**  Let `B` be the signed matrix of the
antisymmetric part: for representatives `a < τ a`, `b < τ b` its entry is `[a ~ b] - [a ~ τ b]`,
and it is zero elsewhere.  For `Q` a set of edges of the matching graph let `B^Q` be `B` with the
entries on `Q` negated.  WD: whenever every power of `B^Q` has the same diagonal as the same
power of `B`, the set `Q` is a cut of the matching graph. -/
def WDCond (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  by classical exact (∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).edgeSet → (∀ (k : ℕ) (i : Fin n), ((Matrix.of (fun a b : Fin n => (if s(a, b) ∈ Q then (-1 : ℤ) else 1) * (if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0))) ^ k) i i = ((Matrix.of (fun a b : Fin n => if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0)) ^ k) i i) → ∃ S : Finset (Fin n), Q = ((SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))) ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset)

/-- Edges of the matching graph join representatives with a perfect-matching block. -/
lemma mg_adj (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (hτ : ∀ x, τ (τ x) = x)
    (haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (a b : Fin n) (h : (MG G τ).Adj a b) :
    a < τ a ∧ b < τ b ∧ ¬ (G.Adj a b ↔ G.Adj a (τ b)) := by
  obtain ⟨_, h | h⟩ := h
  · exact h
  · refine ⟨h.2.1, h.1, ?_⟩
    have e : G.Adj b (τ a) ↔ G.Adj a (τ b) := by
      have := haut b (τ a)
      rw [hτ] at this
      rw [← this, G.adj_comm]
    have h3 := h.2.2
    rw [G.adj_comm b a, e] at h3
    exact h3

open Recon.Checked.L_found_matching_twist_normal_form in
/-- **The signed closed-walk tie.**  Under integral H1, if `K` is identically card-aligned with
`G` and differs from `G` on representatives exactly on `Q` (a set of edges of the matching graph),
then every power of the `Q`-twisted signed matrix has the same diagonal as that power of the
signed matrix of `G`. -/
theorem signed_tie (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
    (Q : Finset (Sym2 (Fin n))) (hQM : (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet)
    (g : ∀ x, Recon.card G x ≃g Recon.card K x)
    (hKQ : ∀ a b, a < τ a → b < τ b →
      (K.Adj a b ↔ ((G.Adj a b ∧ s(a, b) ∉ Q) ∨ (s(a, b) ∈ Q ∧ ¬ G.Adj a b)))) :
    by classical exact (∀ (k : ℕ) (i : Fin n), ((Matrix.of (fun a b : Fin n => (if s(a, b) ∈ Q then (-1 : ℤ) else 1) * (if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0))) ^ k) i i = ((Matrix.of (fun a b : Fin n => if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0)) ^ k) i i) := by
  classical
  have hΔ := pm_rows hn G K τ h1.2.2 g
  have htie := closed_tie hn G K g
  have hGs : ∀ x y, G.adjMatrix ℤ x y = G.adjMatrix ℤ y x := fun x y =>
    G.isSymm_adjMatrix.apply y x
  have hKs : ∀ x y, K.adjMatrix ℤ x y = K.adjMatrix ℤ y x := fun x y =>
    K.isSymm_adjMatrix.apply y x
  have hGi : ∀ x y, G.adjMatrix ℤ (τ x) (τ y) = G.adjMatrix ℤ x y := fun x y => by
    simp only [SimpleGraph.adjMatrix_apply, h1.2.1]
  have hKi : ∀ x y, K.adjMatrix ℤ (τ x) (τ y) = K.adjMatrix ℤ x y := by
    intro x y
    have a1 := hΔ (τ x) y
    have a2 := hΔ y x
    have a3 := hKs (τ x) y
    have a4 := hGs (τ x) y
    have a5 := hKs y x
    have a6 := hGs y x
    have a7 := hGi x y
    linarith
  have hsym := sym_part (G.adjMatrix ℤ) (K.adjMatrix ℤ) τ h1.1 hGi hΔ
  have hB : ∀ (k : ℕ) (i : Fin n),
      (Bm (K.adjMatrix ℤ) τ ^ k) i i = (Bm (G.adjMatrix ℤ) τ ^ k) i i := by
    intro k i
    by_cases hi : i < τ i
    · rw [Bm_pow _ τ h1.1 hKi k i i hi hi, Bm_pow _ τ h1.1 hGi k i i hi hi]
      have a := htie k i
      have b := hsym k i i
      linarith
    · rcases k with _ | k
      · rw [pow_zero, pow_zero]
      · rw [Bm_pow_nonrep _ _ _ _ _ hi, Bm_pow_nonrep _ _ _ _ _ hi]
  have hcB : Matrix.of (fun a b : Fin n => if a < τ a ∧ b < τ b then
      (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0)
      = Bm (G.adjMatrix ℤ) τ := by
    ext a b
    simp only [Matrix.of_apply, Bm_apply, SimpleGraph.adjMatrix_apply]
  have hBK : Matrix.of (fun a b : Fin n => (if s(a, b) ∈ Q then (-1 : ℤ) else 1) *
      (if a < τ a ∧ b < τ b then
        (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0))
      = Bm (K.adjMatrix ℤ) τ := by
    ext a b
    rw [Matrix.of_apply, Bm_apply]
    by_cases hab : a < τ a ∧ b < τ b
    · simp only [hab, and_self, ite_true]
      have hd := hΔ a b
      have hKab := hKQ a b hab.1 hab.2
      simp only [SimpleGraph.adjMatrix_apply] at hd ⊢
      by_cases hQ : s(a, b) ∈ Q
      · have hadj : (MG G τ).Adj a b := hQM hQ
        obtain ⟨-, -, hiff⟩ := mg_adj G τ h1.1 h1.2.1 a b hadj
        have hK' : K.Adj a b ↔ ¬ G.Adj a b := by
          rw [hKab]; tauto
        simp only [hQ, ite_true]
        by_cases h : G.Adj a b
        · have h' : ¬ G.Adj a (τ b) := fun h' => hiff ⟨fun _ => h', fun _ => h⟩
          have hk : ¬ K.Adj a b := fun hk => (hK'.mp hk) h
          simp only [h, h', hk, ite_true, ite_false] at hd ⊢
          linarith
        · have h' : G.Adj a (τ b) := by
            by_contra h'
            exact hiff ⟨fun x => absurd x h, fun x => absurd x h'⟩
          have hk : K.Adj a b := hK'.mpr h
          simp only [h, h', hk, ite_true, ite_false] at hd ⊢
          linarith
      · have hK' : K.Adj a b ↔ G.Adj a b := by
          rw [hKab]; tauto
        simp only [hQ, ite_false, hK'] at hd ⊢
        linarith
    · simp only [hab, ite_false, mul_zero]
  intro k i
  rw [hBK, hcB]
  exact hB k i

/-- Labels give a cut (second half of the checked `forest_cut`, for any graph `M`). -/
lemma cut_of_labels (M : SimpleGraph (Fin n)) (Q : Finset (Sym2 (Fin n)))
    (hq : (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet) (lab : Fin n → Prop)
    (hlab : ∀ x y, M.Adj x y → (s(x, y) ∈ Q ↔ ¬ (lab x ↔ lab y))) :
    ∃ S : Finset (Fin n), Q =
      (M ⊓ SimpleGraph.fromRel (fun i j => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset := by
  classical
  refine ⟨Finset.univ.filter lab, ?_⟩
  ext a
  obtain ⟨x, y⟩ := a
  simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
    SimpleGraph.fromRel_adj, Finset.mem_filter, Finset.mem_univ, true_and]
  have sub : s(x, y) ∈ Q → M.Adj x y := fun h => hq h
  by_cases hxy : M.Adj x y
  · have := hlab x y hxy
    have := hxy.ne
    tauto
  · tauto

/-- **Tie dichotomy (shape of a non-cut tie; no deck, no second graph).**  Let `Q` be a set
of edges of the matching graph whose twisted signed matrix has the same power diagonals as the
signed matrix.  Then either `Q` is a cut, or there is a cycle `p` of the matching graph with an
odd number of `Q`-edges such that EVERY vertex of `p` lies on two cycles of the length of `p`,
both with an odd number of `Q`-edges, of different sign. -/
theorem tie_dichotomy (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (hτ : ∀ x, τ (τ x) = x)
    (haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    by classical exact (∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet → (∀ (k : ℕ) (i : Fin n), ((Matrix.of (fun a b : Fin n => (if s(a, b) ∈ Q then (-1 : ℤ) else 1) * (if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0))) ^ k) i i = ((Matrix.of (fun a b : Fin n => if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0)) ^ k) i i) → (∃ S : Finset (Fin n), Q = CUTS G τ S) ∨ ∃ (j : Fin n) (p : (MG G τ).Walk j j), p.IsCycle ∧ dp (fun a b : Fin n => if s(a, b) ∈ Q then (-1 : ℤ) else 1) p = -1 ∧ ∀ v ∈ p.support, ∃ (a b : (MG G τ).Walk v v), a.IsCycle ∧ b.IsCycle ∧ a.length = p.length ∧ b.length = p.length ∧ dp (fun a b : Fin n => if s(a, b) ∈ Q then (-1 : ℤ) else 1) a = -1 ∧ dp (fun a b : Fin n => if s(a, b) ∈ Q then (-1 : ℤ) else 1) b = -1 ∧ dp (fun a b : Fin n => if G.Adj a b then (1 : ℤ) else -1) a ≠ dp (fun a b : Fin n => if G.Adj a b then (1 : ℤ) else -1) b) := by
  classical
  intro Q hQM htie
  let q : Fin n → Fin n → ℤ := fun a b => if s(a, b) ∈ Q then -1 else 1
  let c : Fin n → Fin n → ℤ := fun a b => if a < τ a ∧ b < τ b then
    (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0
  let σ : Fin n → Fin n → ℤ := fun a b => if G.Adj a b then 1 else -1
  have hq : ∀ a b, q a b = 1 ∨ q a b = -1 := fun a b => by
    simp only [q]; split_ifs <;> simp
  have hqs : ∀ a b, q a b = q b a := fun a b => by
    simp only [q, Sym2.eq_swap]
  have hqd : ∀ a, q a a = 1 := by
    intro a
    have hna : s(a, a) ∉ Q := fun h => (MG G τ).loopless.irrefl a (hQM h)
    simp only [q, hna, ite_false]
  have hcval : ∀ a b, a < τ a → b < τ b → ¬ (G.Adj a b ↔ G.Adj a (τ b)) → c a b = σ a b := by
    intro a b ha hb hiff
    simp only [c, σ, ha, hb, and_self, ite_true]
    by_cases h : G.Adj a b
    · have h' : ¬ G.Adj a (τ b) := fun h' => hiff ⟨fun _ => h', fun _ => h⟩
      simp [h, h']
    · have h' : G.Adj a (τ b) := by
        by_contra h'
        exact hiff ⟨fun x => absurd x h, fun x => absurd x h'⟩
      simp [h, h']
  have hσ0 : ∀ a b, σ a b ≠ 0 := fun a b => by
    simp only [σ]; split_ifs <;> norm_num
  have hM : ∀ a b, c a b ≠ 0 → a ≠ b → (MG G τ).Adj a b ∧ c a b = σ a b := by
    intro a b hne hab
    by_cases hr : a < τ a ∧ b < τ b
    · have hiff : ¬ (G.Adj a b ↔ G.Adj a (τ b)) := by
        intro hiff
        apply hne
        simp only [c, hr, and_self, ite_true, hiff, sub_self]
      exact ⟨⟨hab, Or.inl ⟨hr.1, hr.2, hiff⟩⟩, hcval a b hr.1 hr.2 hiff⟩
    · exfalso
      apply hne
      simp only [c, hr, ite_false]
  have hc : ∀ a b, (MG G τ).Adj a b → c a b ≠ 0 := by
    intro a b hab
    obtain ⟨ha, hb, hiff⟩ := mg_adj G τ hτ haut a b hab
    rw [hcval a b ha hb hiff]
    exact hσ0 a b
  have htie' : ∀ (k : ℕ) (i : Fin n),
      ((Matrix.of fun a b => q a b * c a b) ^ k) i i = ((Matrix.of c) ^ k) i i := htie
  by_cases hex : ∃ k, Bad q c k
  · right
    obtain ⟨j, p, hp, hpl, hqp, hall⟩ := least_bad_shape (MG G τ) c q σ hq hqs hqd hM htie'
      (Nat.find hex) (Nat.find_spec hex) (fun k' h => Nat.find_min hex h)
    refine ⟨j, p, hp, hqp, fun v hv => ?_⟩
    obtain ⟨a, b, ha, hb, hla, hlb, hqa, hqb, hne⟩ := hall v hv
    exact ⟨a, b, ha, hb, hla.trans hpl.symm, hlb.trans hpl.symm, hqa, hqb, hne⟩
  · left
    have hnb : ∀ k, ¬ Bad q c k := fun k hk => hex ⟨k, hk⟩
    obtain ⟨lab, hlab⟩ := labels_of_no_bad (MG G τ) c q hq hqs hc hnb
    refine cut_of_labels (MG G τ) Q hQM lab fun x y hxy => ?_
    have h3 : q x y = -1 ↔ s(x, y) ∈ Q := by
      simp only [q]; split_ifs with h <;> simp [h]
    rw [← h3]
    exact hlab x y hxy

/-- **The sharp PM+ condition implies WD** (the combinatorial half of Theorem PM+; no deck, no
second graph: a statement about signatures on one matching graph). -/
theorem wd_of_pure (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (hτ : ∀ x, τ (τ x) = x)
    (haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) (hpm : PMpureCond G τ) : WDCond G τ := by
  classical
  intro Q hQM htie
  rcases tie_dichotomy G τ hτ haut Q hQM htie with h | ⟨j, p, hp, -, hall⟩
  · exact h
  · exfalso
    obtain ⟨v, hv, hpure⟩ := hpm j p hp
    obtain ⟨a, b, ha, hb, hla, hlb, -, -, hne⟩ := hall v hv
    exact hne (hpure a b ha hb hla hlb)

/-- **Theorem WD (cut form).**  Under integral H1 and WD, every matching twist that is
identically card-aligned with `G` is the twist along a cut of the matching graph. -/
theorem wd_cut (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
    (hwd : WDCond G τ) (Q : Finset (Sym2 (Fin n)))
    (hQM : (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet)
    (hcards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v)) :
    ∃ S : Finset (Fin n), Q = CUTS G τ S := by
  have hKQ : ∀ a b, a < τ a → b < τ b →
      ((TW G τ Q).Adj a b ↔ ((G.Adj a b ∧ s(a, b) ∉ Q) ∨ (s(a, b) ∈ Q ∧ ¬ G.Adj a b))) := by
    intro a b ha hb
    change (G.Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).Adj
        (min a (τ a)) (min b (τ b))) ∨
      ((SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).Adj (min a (τ a)) (min b (τ b)) ∧
        ¬ G.Adj a b) ↔ _
    rw [min_eq_left ha.le, min_eq_left hb.le, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    have hne : s(a, b) ∈ Q → a ≠ b := fun h => (show (MG G τ).Adj a b from hQM h).ne
    tauto
  exact hwd Q hQM (signed_tie hn G (TW G τ Q) τ h1 Q hQM (fun x => (hcards x).some) hKQ)

/-- **Theorem PM+ (cut form).**  Under integral H1 and sharp PM+, every matching twist that is
identically card-aligned with `G` is the twist along a cut of the matching graph. -/
theorem pmplus_cut (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
    (hpm : PMpureCond G τ) (Q : Finset (Sym2 (Fin n)))
    (hQM : (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet)
    (hcards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v)) :
    ∃ S : Finset (Fin n), Q = CUTS G τ S :=
  wd_cut hn G τ h1 (wd_of_pure G τ h1.1 h1.2.1 hpm) Q hQM hcards

/-- The family PM+ (paper form): integral H1 for some involution `τ`, and `PMplusCond` for it. -/
def PMplusClass : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => ∃ τ : Fin n ≃ Fin n, H1 G τ ∧ PMplusCond G τ

/-- The family PM+ (sharp form): integral H1 for some involution `τ`, and `PMpureCond` for it. -/
def PMpureClass : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => ∃ τ : Fin n ≃ Fin n, H1 G τ ∧ PMpureCond G τ

/-- The family WD: integral H1 for some involution `τ`, and `WDCond` for it. -/
def WDClass : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => ∃ τ : Fin n ≃ Fin n, H1 G τ ∧ WDCond G τ

def cardTransport (H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Recon.card (H.comap σ) x ≃g Recon.card H (σ x) where
  toEquiv := σ.subtypeEquiv (fun a => by simp)
  map_rel_iff' := by
    intro a b
    rfl

def comapIso (H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) : H.comap σ ≃g H where
  toEquiv := σ
  map_rel_iff' := by
    intro a b
    rfl

/-- **Theorem WD.**  Every graph of the family WD is reconstructible. -/
theorem wd_reconstructible : Recon.ClassReconstructible WDClass := by
  intro n hn G hG H hhyp
  obtain ⟨τ, h1, hwd⟩ := hG
  obtain ⟨σ, hσ⟩ := hhyp
  have NF := Recon.Checked.L_found_matching_twist_normal_form n hn G τ h1.1 h1.2.1 h1.2.2
  have hcK : ∀ x, Nonempty (Recon.card G x ≃g Recon.card (H.comap σ) x) := fun x =>
    ⟨(hσ x).some.trans (cardTransport H σ x).symm⟩
  obtain ⟨Q, hQM, hKQ⟩ := NF.1 (H.comap σ) hcK
  have hKQ' : H.comap σ = TW G τ Q := hKQ
  obtain ⟨S, hS⟩ := wd_cut hn G τ h1 hwd Q hQM (by rw [← hKQ']; exact hcK)
  have e' : Nonempty (G ≃g TW G τ (CUTS G τ S)) := (NF.2.1 S).2
  obtain ⟨e⟩ := e'
  rw [← hS, ← hKQ'] at e
  exact ⟨e.trans (comapIso H σ)⟩

/-- **Theorem PM+ (sharp form).**  Every graph of the sharp family is reconstructible. -/
theorem pmpure_reconstructible : Recon.ClassReconstructible PMpureClass := by
  intro n hn G hG
  obtain ⟨τ, h1, hpm⟩ := hG
  exact wd_reconstructible n hn G ⟨τ, h1, wd_of_pure G τ h1.1 h1.2.1 hpm⟩

/-- **Theorem PM+ (paper form).**  Every graph of the family PM+ is reconstructible. -/
theorem pmplus_reconstructible : Recon.ClassReconstructible PMplusClass := by
  intro n hn G hG
  obtain ⟨τ, h1, hpm⟩ := hG
  exact pmpure_reconstructible n hn G ⟨τ, h1, pure_of_pmplus G τ hpm⟩


/-! ## Round 57: fractional isomorphism of cards, combined with the signed closed-walk tie -/

/-- Fractional isomorphism of the two cards at `v`, written on `Fin n` and for arbitrary
decidability data: a nonnegative rational matrix, zero on the row and the column of `v`, with all
other row and column sums `1`, that intertwines the two adjacency matrices with the row and the
column of `v` set to zero. -/
def FracRel (n : ℕ) (G K : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ (dG : DecidableRel G.Adj) (dK : DecidableRel K.Adj),
    ∃ X : Matrix (Fin n) (Fin n) ℚ, (∀ a b : Fin n, 0 ≤ X a b) ∧
      (∀ a : Fin n, a ≠ v → ∑ b : Fin n, X a b = 1) ∧
      (∀ b : Fin n, b ≠ v → ∑ a : Fin n, X a b = 1) ∧ (∀ a : Fin n, X a v = 0 ∧ X v a = 0) ∧
      (Matrix.of (fun a b : Fin n =>
          if a = v ∨ b = v then (0 : ℚ) else @ite ℚ (G.Adj a b) (dG a b) 1 0)) * X =
        X * (Matrix.of (fun a b : Fin n =>
          if a = v ∨ b = v then (0 : ℚ) else @ite ℚ (K.Adj a b) (dK a b) 1 0))

/-- Isomorphic cards are fractionally isomorphic (take the permutation matrix). -/
theorem frac_of_iso (n : ℕ) (G K : SimpleGraph (Fin n)) (v : Fin n)
    (he : Nonempty (Recon.card G v ≃g Recon.card K v)) : FracRel n G K v := by
  classical
  intro dG dK
  obtain ⟨e⟩ := he
  let π : Equiv.Perm (Fin n) :=
    Equiv.Perm.ofSubtype (p := fun x : Fin n => x ∈ ({v}ᶜ : Set (Fin n))) e.toEquiv
  have hmem : ∀ a : Fin n, a ≠ v → a ∈ ({v}ᶜ : Set (Fin n)) := fun a ha => by simpa using ha
  have hπv : π v = v :=
    Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x : Fin n => x ∈ ({v}ᶜ : Set (Fin n)))
      e.toEquiv (by simp)
  have hπ : ∀ (a : Fin n) (ha : a ≠ v), π a = (e ⟨a, hmem a ha⟩ : Fin n) := fun a ha =>
    Equiv.Perm.ofSubtype_apply_of_mem (p := fun x : Fin n => x ∈ ({v}ᶜ : Set (Fin n)))
      e.toEquiv (hmem a ha)
  have hπne : ∀ a : Fin n, a ≠ v → π a ≠ v := by
    intro a ha h
    rw [← hπv] at h
    exact ha (π.injective h)
  have hsne : ∀ c : Fin n, c ≠ v → π.symm c ≠ v := by
    intro c hc h
    apply hc
    have := congrArg π h
    rw [Equiv.apply_symm_apply, hπv] at this
    exact this
  have hadj : ∀ a b : Fin n, a ≠ v → b ≠ v → (K.Adj (π a) (π b) ↔ G.Adj a b) := by
    intro a b ha hb
    rw [hπ a ha, hπ b hb]
    exact e.map_rel_iff (a := ⟨a, hmem a ha⟩) (b := ⟨b, hmem b hb⟩)
  refine ⟨Matrix.of (fun a b : Fin n => if a ≠ v ∧ π a = b then (1 : ℚ) else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [Matrix.of_apply]
    split_ifs <;> norm_num
  · intro a ha
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (π a)]
    · simp [ha]
    · intro b _ hb
      have hX : ¬ (a ≠ v ∧ π a = b) := fun h => hb h.2.symm
      simp only [hX, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b hb
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (π.symm b)]
    · simp [hsne b hb]
    · intro a _ ha
      have hX : ¬ (a ≠ v ∧ π a = b) := by
        rintro ⟨_, h⟩
        apply ha
        rw [← h, Equiv.symm_apply_apply]
      simp only [hX, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a
    constructor
    · have hX : ¬ (a ≠ v ∧ π a = v) := fun h => hπne a h.1 h.2
      simp only [Matrix.of_apply, hX, ↓reduceIte]
    · have hX : ¬ (v ≠ v ∧ π v = a) := fun h => h.1 rfl
      simp only [Matrix.of_apply, hX, ↓reduceIte]
  · ext a c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (π.symm c), Finset.sum_eq_single (π a)]
    · by_cases ha : a = v
      · subst ha
        simp
      · by_cases hc : c = v
        · subst hc
          have h1 : π.symm c = c := by
            rw [Equiv.symm_apply_eq, hπv]
          simp [h1]
        · have hs := hsne c hc
          have hp := hπne a ha
          have key := hadj a (π.symm c) ha hs
          rw [Equiv.apply_symm_apply] at key
          by_cases hG : G.Adj a (π.symm c)
          · have hK := key.mpr hG
            simp [ha, hs, hp, hc, hG, hK]
          · have hK : ¬ K.Adj (π a) c := fun h => hG (key.mp h)
            simp [ha, hs, hp, hc, hG, hK]
    · intro b _ hb
      have hX : ¬ (a ≠ v ∧ π a = b) := fun h => hb h.2.symm
      simp only [hX, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      have hX : ¬ (b ≠ v ∧ π b = c) := by
        rintro ⟨_, h⟩
        apply hb
        rw [← h, Equiv.symm_apply_apply]
      simp only [hX, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h


/-- Condition WF (G-only): every set `Q` of matching edges whose twisted signed matrix has the same
diagonal of every power AND whose twist has, at every vertex, a card fractionally isomorphic to the
card of `G`, is a cut of the matching graph. -/
def WFCond (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) : Prop :=
  by classical exact (∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).edgeSet → (∀ (k : ℕ) (i : Fin n), ((Matrix.of (fun a b : Fin n => (if s(a, b) ∈ Q then (-1 : ℤ) else 1) * (if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0))) ^ k) i i = ((Matrix.of (fun a b : Fin n => if a < τ a ∧ b < τ b then (if G.Adj a b then (1 : ℤ) else 0) - (if G.Adj a (τ b) then (1 : ℤ) else 0) else 0)) ^ k) i i) → (∀ v : Fin n, (∃ X : Matrix (Fin n) (Fin n) ℚ, (∀ a b : Fin n, 0 ≤ X a b) ∧ (∀ a : Fin n, a ≠ v → ∑ b : Fin n, X a b = 1) ∧ (∀ b : Fin n, b ≠ v → ∑ a : Fin n, X a b = 1) ∧ (∀ a : Fin n, X a v = 0 ∧ X v a = 0) ∧ (Matrix.of (fun a b : Fin n => if a = v ∨ b = v then (0 : ℚ) else if G.Adj a b then 1 else 0)) * X = X * (Matrix.of (fun a b : Fin n => if a = v ∨ b = v then (0 : ℚ) else if ((G \ ((SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap (fun x : Fin n => min x (τ x)))) ⊔ (((SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap (fun x : Fin n => min x (τ x))) \ G)).Adj a b then 1 else 0)))) → ∃ S : Finset (Fin n), Q = ((SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))) ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset)

/-- The family WF: integral H1 for some involution, and `WFCond` for it. -/
def WFClass : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
  fun n G => ∃ τ : Fin n ≃ Fin n, H1 G τ ∧ WFCond G τ

/-- The walk-diagonal family is inside the family WF. -/
theorem wf_of_wd (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h : WDCond G τ) : WFCond G τ :=
  fun Q hQ htie _ => h Q hQ htie

/-- Every graph of the family WF is reconstructible. -/
theorem wf_reconstructible : Recon.ClassReconstructible WFClass := by
  intro n hn G hG H hhyp
  obtain ⟨τ, h1, hc⟩ := hG
  obtain ⟨σ, hσ⟩ := hhyp
  have NF := Recon.Checked.L_found_matching_twist_normal_form n hn G τ h1.1 h1.2.1 h1.2.2
  have hcK : ∀ x, Nonempty (Recon.card G x ≃g Recon.card (H.comap σ) x) := fun x =>
    ⟨(hσ x).some.trans (cardTransport H σ x).symm⟩
  obtain ⟨Q, hQM, hKQ⟩ := NF.1 (H.comap σ) hcK
  have hKQ' : H.comap σ = TW G τ Q := hKQ
  have hcards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v) := by
    rw [← hKQ']
    exact hcK
  have hKQ2 : ∀ a b, a < τ a → b < τ b →
      ((TW G τ Q).Adj a b ↔ ((G.Adj a b ∧ s(a, b) ∉ Q) ∨ (s(a, b) ∈ Q ∧ ¬ G.Adj a b))) := by
    intro a b ha hb
    change (G.Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).Adj
        (min a (τ a)) (min b (τ b))) ∨
      ((SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).Adj (min a (τ a)) (min b (τ b)) ∧
        ¬ G.Adj a b) ↔ _
    rw [min_eq_left ha.le, min_eq_left hb.le, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    have hne : s(a, b) ∈ Q → a ≠ b := fun h => (show (MG G τ).Adj a b from hQM h).ne
    tauto
  have htie := signed_tie hn G (TW G τ Q) τ h1 Q hQM (fun x => (hcards x).some) hKQ2
  obtain ⟨S, hS⟩ := hc Q hQM htie (fun v => frac_of_iso n G (TW G τ Q) v (hcards v) _ _)
  have hS' : Q = CUTS G τ S := hS
  have e' : Nonempty (G ≃g TW G τ (CUTS G τ S)) := (NF.2.1 S).2
  obtain ⟨e⟩ := e'
  rw [← hS', ← hKQ'] at e
  exact ⟨e.trans (comapIso H σ)⟩

end Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__wf

theorem Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__wf : Recon.Statements.S_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__wf := by
  intro n hn G hG
  exact Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__h1_cyclic__no_rgd_conn__r__x__rest__r__r__wf.wf_reconstructible n hn G hG
