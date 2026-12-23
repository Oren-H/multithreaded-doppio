import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Prove.F9.PinRec
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.M1.LinkHC
import ConLecheX86.Prove.Env.View

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinCv

def cvH (cv : CValH) (hs : List (BitVec 32)) (b : Nat) : Prop :=
  cv.name = (hs.getD (b + 1) 0#32).toNat ∧ cv.type = (hs.getD (b + 2) 0#32).toNat ∧
    cv.lps = ((hs.drop (b + 4)).take (hs.getD (b + 3) 0#32).toNat).map BitVec.toNat

theorem getD_of_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Under `WF`, a list of name handles is fixed by its decode. -/
theorem decNs_inj {st : Store} (hwf : st.WF) :
    ∀ {L L' : List Handle} {ps : List Name}, L.mapM st.decodeN = some ps → L'.mapM st.decodeN = some ps →
      L = L' := by
  intro L
  induction L with
  | nil =>
    intro L' ps h h'
    have e : ps = [] := mapM_nil_some.mp h
    subst e
    cases L' with
    | nil => rfl
    | cons a l =>
      obtain ⟨_, _, _, _, hM⟩ := mapM_cons_some.mp h'
      exact nomatch hM
  | cons a l ih =>
    intro L' ps h h'
    obtain ⟨n, ns, hn, hl, rfl⟩ := mapM_cons_some.mp h
    cases L' with
    | nil => exact absurd (mapM_nil_some.mp h') (List.cons_ne_nil _ _)
    | cons a' l' =>
      obtain ⟨n', ns', hn', hl', hM⟩ := mapM_cons_some.mp h'
      obtain ⟨rfl, rfl⟩ := List.cons.inj hM
      rw [decodeN_inj hwf hn hn', ih hl hl']

/-- The cells `i ..` of the H area decode to the names `ps` cell by cell: their handles decode to `ps`. -/
theorem slice_decNs {st : Store} {hs : List (BitVec 32)} :
    ∀ (ps : List Name) (i : Nat), i + ps.length ≤ hs.length →
      (∀ j x, ps[j]? = some x → st.decodeN (hs.getD (i + j) 0#32).toNat = some x) →
      (((hs.drop i).take ps.length).map BitVec.toNat).mapM st.decodeN = some ps := by
  intro ps
  induction ps with
  | nil => intro i _ _; simp
  | cons p ps ih =>
    intro i hl hd
    have hi : i < hs.length := by simp only [List.length_cons] at hl; omega
    rw [List.drop_eq_getElem_cons hi, List.length_cons, List.take_succ_cons, List.map_cons]
    have h0 : st.decodeN hs[i].toNat = some p := by
      have := hd 0 p rfl
      rwa [Nat.add_zero, getD_of_lt hi] at this
    have h1 := ih (i + 1) (by simp only [List.length_cons] at hl; omega) (fun j x hx => by
      have := hd (j + 1) x (by simpa using hx)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this)
    exact mapM_cons_some.mpr ⟨p, ps, h0, h1, rfl⟩

theorem cvH_iff {st : Store} {cv : CValH} {v : ConstantVal} {hs : List (BitVec 32)} {b : Nat}
    {pin : ConstantVal} (hwf : st.WF) (hv : st.decCV cv = some v) (hp : PinRecAt st hs b pin)
    (hk : b + 4 + (hs.getD (b + 3) 0#32).toNat ≤ hs.length) :
    cvH cv hs b ↔ matchesPinH st cv pin = true := by
  obtain ⟨h1, h2, h3⟩ := decCV_iff.mp hv
  obtain ⟨p1, p2, p3, p4⟩ := hp
  rw [p3] at hk
  have hsl := slice_decNs (st := st) pin.levelParams (b + 4) hk p4
  simp only [cvH, p3, matchesPinH, Bool.and_eq_true, pinEqN_eq h1, pinEqE_eq h3, beq_iff_eq]
  constructor
  · rintro ⟨e1, e2, e3⟩
    rw [e1, p1] at h1
    rw [e2, p2] at h3
    exact ⟨⟨(Option.some.inj h1).symm, by rw [e3]; exact hsl⟩, (Option.some.inj h3).symm⟩
  · rintro ⟨⟨e1, e2⟩, e3⟩
    exact ⟨decodeN_inj hwf (h1.trans (congrArg some e1)) p1, decodeE_inj hwf (h3.trans (congrArg some e3)) p2,
      decNs_inj hwf e2 hsl⟩

/-! ## `cvM` on the handles of a model value -/

theorem setw_eq {r : BitVec 64} {n : Nat} {c : BitVec 32} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    r.setWidth 32 = c ↔ n = c.toNat := by
  subst hr
  have h64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by decide))
  rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn]

/-- The list's cells, as numbers, are the value's level-parameter handles. -/
theorem lps_map {x : Args} {cv : CValH} (hc : cnt x = cv.lps.length)
    (hl : ∀ i (hi : i < cv.lps.length), ((halves x.lw).getD (2 * x.o + 1 + i) 0#32).toNat = cv.lps[i])
    (hlen : 2 * x.o + 1 + cnt x ≤ (halves x.lw).length) :
    (LpsEqRW.sl (halves x.lw) (2 * x.o + 1) (cnt x)).map BitVec.toNat = cv.lps := by
  apply List.ext_getElem
  · rw [List.length_map, LpsEqRW.sl_length hlen, hc]
  · intro i h1 h2
    have hi : 2 * x.o + 1 + i < (halves x.lw).length := by
      rw [List.length_map, LpsEqRW.sl_length hlen] at h1; omega
    rw [List.getElem_map, ← hl i h2, getD_of_lt hi]
    simp only [LpsEqRW.sl, List.getElem_take, List.getElem_drop]

/-- **`pin_cv_ok`'s decision on the handles of a model value `cv`**: the name in `rdi`, the type in `rdx`, the
list's count and cells `cv.lps`. -/
theorem pinCv_link {x : Args} {t : MachineData} {cv : CValH}
    (hn : t.regs.rdi.toBitVec = BitVec.ofNat 64 cv.name) (hn32 : cv.name < 2 ^ 32)
    (ht : t.regs.rdx.toBitVec = BitVec.ofNat 64 cv.type) (ht32 : cv.type < 2 ^ 32)
    (hc : cnt x = cv.lps.length)
    (hl : ∀ i (hi : i < cv.lps.length), ((halves x.lw).getD (2 * x.o + 1 + i) 0#32).toNat = cv.lps[i])
    (hlen : 2 * x.o + 1 + cnt x ≤ (halves x.lw).length) :
    cvM x t ↔ cvH cv x.hs x.b := by
  have hm := lps_map hc hl hlen
  unfold cvM cvH
  rw [setw_eq hn hn32, setw_eq ht ht32, ← hm, List.map_inj_right (fun _ _ h => BitVec.eq_of_toNat_eq h)]
  exact Iff.rfl

/-- **The returned word is the model's**: `pinCvC`'s `rax` is `1` exactly when `matchesPinH st cv pin`. -/
theorem pinCv_model {st : Store} {x : Args} {t : MachineData} {cv : CValH} {v pin : ConstantVal}
    (hwf : st.WF) (hv : st.decCV cv = some v) (hp : PinRecAt st x.hs x.b pin)
    (hk : x.b + 4 + kp x ≤ x.hs.length)
    (hn : t.regs.rdi.toBitVec = BitVec.ofNat 64 cv.name) (hn32 : cv.name < 2 ^ 32)
    (ht : t.regs.rdx.toBitVec = BitVec.ofNat 64 cv.type) (ht32 : cv.type < 2 ^ 32)
    (hc : cnt x = cv.lps.length)
    (hl : ∀ i (hi : i < cv.lps.length), ((halves x.lw).getD (2 * x.o + 1 + i) 0#32).toNat = cv.lps[i])
    (hlen : 2 * x.o + 1 + cnt x ≤ (halves x.lw).length) :
    (if cvM x t then 1#64 else 0#64) = (if matchesPinH st cv pin then 1#64 else 0#64) := by
  have e := (pinCv_link hn hn32 ht ht32 hc hl hlen).trans (cvH_iff hwf hv hp hk)
  by_cases h : cvM x t
  · have h' := e.mp h
    simp only [h, h', ↓reduceIte]
  · have h' : matchesPinH st cv pin = false := by simpa [e] using h
    simp only [h, h', ↓reduceIte, Bool.false_eq_true]

/-! ## The list hypotheses from a counted u32 list of the environment view -/

/-- **A counted u32 list (`ListAt`) as u32 halves**: the count at half `2 p`, the handles from `2 p + 1`, all
inside the list. -/
theorem listAt_halves {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat}
    (h : ConLecheX86.Prove.Env.ListAt ws lim p hs) (hlim : lim ≤ ws.length) :
    ((halves ws).getD (2 * p) 0#32).toNat = hs.length ∧
      (∀ i (hi : i < hs.length), ((halves ws).getD (2 * p + 1 + i) 0#32).toNat = hs[i]) ∧
      2 * p + 1 + hs.length ≤ (halves ws).length := by
  obtain ⟨hw, h0, hi⟩ := h
  refine ⟨?_, fun i hi' => ?_, ?_⟩
  · have e := halves_getD ws p 0
    rw [Nat.add_zero] at e
    rw [e]; exact h0
  · rw [show 2 * p + 1 + i = 2 * p + (i + 1) by omega, halves_getD]
    exact hi i hi'
  · rw [halves_length]
    unfold ConLecheX86.Prove.Env.listWords at hw
    omega

end ConLecheX86.Prove.F9.PinCv
