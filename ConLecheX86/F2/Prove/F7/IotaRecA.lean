import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.Prove.F7.IotaRecA

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRecA
open_if_ns ConLecheX86.Prove.F7.IotaRecA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The frame's memory -/

/-- The 248 bytes below `r`: the four pushed words, the 216-byte frame, and the rest of the stack area. -/
theorem frame248 {lo r : BitVec 64} (h : lo.toNat + 248 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 248#64) 216 ∗ memRegion lo ((r - 248#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e248 : (r - 248#64).toNat = r.toNat - 248 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e248, memRegion_split_below (n := 248) h]
  have s0 := memRegion_split (r - BitVec.ofNat 64 248) 216 32 (by omega)
  have s1 := memRegion_split (r - BitVec.ofNat 64 32) 8 24 (by omega)
  have s2 := memRegion_split (r - BitVec.ofNat 64 24) 8 16 (by omega)
  have s3 := memRegion_split (r - BitVec.ofNat 64 16) 8 8 (by omega)
  have f0 : r - BitVec.ofNat 64 248 + BitVec.ofNat 64 216 = r - BitVec.ofNat 64 32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f1 : r - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 24 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f2 : r - BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f3 : r - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [f0] at s0; rw [f1] at s1; rw [f2] at s2; rw [f3] at s3
  rw [show (248 : Nat) = 216 + 32 by rfl, s0, show (32 : Nat) = 8 + 24 by rfl, s1,
    show (24 : Nat) = 8 + 16 by rfl, s2, show (16 : Nat) = 8 + 8 by rfl, s3]
  simp only [sepConj_assoc]
  ac_rfl

theorem cells_words : ∀ (k : Nat) (a : BitVec 64),
    cells a k ⊢ ∃∗ ws : {ws : List (BitVec 64) // ws.length = k}, (a ↦₆₄* ws.1)
  | 0, a => fun _ h0 => ⟨⟨[], rfl⟩, h0⟩
  | k + 1, a => by
    rw [cells_succ]
    refine Entails.sepExists_elim (fun v => ?_)
    refine Entails.trans (sepConj_mono_right (cells_words k (a + 8#64))) ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim (fun ws => ?_)
    refine Entails.sepExists_right ⟨v :: ws.1, by simp [ws.2]⟩ ?_
    rw [pointsToWords64_cons]
    exact Entails.refl _

/-- The 216-byte frame as 27 words of some values. -/
theorem frame_open {a : BitVec 64} {F : SepProp} {m : DataMem} (hm : m ⊨ memRegion a 216 ∗ F) :
    ∃ fr : List (BitVec 64), fr.length = 27 ∧ m ⊨ (a ↦₆₄* fr) ∗ F := by
  rw [show (216 : Nat) = 8 * 27 by rfl, memRegion_cells a 27 (by decide)] at hm
  have h1 := Satisfies.mono (sepConj_mono_left (cells_words 27 a)) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP, hc⟩ := h1
  obtain ⟨⟨fr, hfr⟩, hP⟩ := hP
  exact ⟨fr, hfr, ⟨hh, hP, hc⟩⟩

/-- The recursor's environment area out of the environment's cells. -/
theorem envCells_split {S : BitVec 64} {e : EnvImg} {base : BitVec 64} {ws : List (BitVec 64)} {lim : Nat}
    (h : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim) : ∃ Rest : SepProp, EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_⟩
    unfold EnvCells; ac_rfl
  · refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_⟩
    unfold EnvCells; ac_rfl

/-- A level list node in the image: its span, its count word (word 1), its u32 cells from byte 16. -/
theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {L : List Handle}
    (hv : st.viewLs? h = some L) :
    h + 2 * (2 + (L.length + 1) / 2) ≤ img.top ∧ img.top ≤ img.us.length ∧ L.length < 2 ^ 32 ∧ h < 2 ^ 32 ∧
      u64At img.us (h + 2) = BitVec.ofNat 64 L.length ∧
      ∀ i (hi : i < L.length), (img.us.getD (h + 4 + i) 0).toNat = L[i] := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hv)
  have hsp := (hok.wf2.span h ent he).2
  rw [hn] at hsp
  have hfit := hok.wf.fits h ent he
  rw [hn] at hfit
  have hfo := (hok.arena.node h ent he).2
  rw [hn] at hfo
  obtain ⟨h1, h2⟩ := hfo
  have htop := hok.top
  have hle := hok.wf.top_le
  have hcap := hok.wf.cap_le
  have hlen := hok.arena.len
  have hb := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hv)).2
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, handle_eq] at hsp
  simp only [Node.fits, decide_eq_true_eq] at hfit
  exact ⟨by rw [htop]; omega, by rw [htop, hlen]; exact hle, hfit, hb, h1, h2⟩

/-- The count unit of a level list node (unit `h + 2`, the low half of the count word `u64At us (h + 2)`). -/
theorem ls_count_unit {us : List (BitVec 32)} {h n : Nat} (hc : u64At us (h + 2) = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = n := by
  have e1 : (us.getD (h + 2) 0#32).toNat = ConLecheX86.Prove.Store.fld (u64At us (h + 2)) 0 32 :=
    (fld_u64At_loU us (h + 2)).symm
  rw [BitVec.toNat_setWidth, e1, hc]
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
  omega

theorem envCells_two (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ ((e.rb ↦₆₄* e.rws) ∗ (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws))) := by
  unfold EnvCells; ac_rfl

theorem eb_ne_rb {S : BitVec 64} {e : EnvImg} {F : SepProp} {m : Mem 64} (hm : m ⊨ EnvCells S e ∗ F)
    (h1 : e.ews ≠ []) (h2 : e.rws ≠ []) : e.eb ≠ e.rb := by
  intro heq
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil h1
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil h2
  obtain ⟨hh, hP, -⟩ := hm
  rw [envCells_two, hw, hv, pointsToWords64_cons, pointsToWords64_cons, heq] at hP
  obtain ⟨h1', h2', -, -, hp, -⟩ := hP
  exact ConLecheX86.Prove.F7.IotaRecA.no_two_cells hp

theorem areaWs_eq {S : BitVec 64} {e : EnvImg} {m : Mem 64} (hm : m ⊨ EnvCells S e ∗ anyHeap)
    {st : Store} {fe : EnvV} {img : StoreImg2} (hr : EnvRep st fe img e)
    {base : BitVec 64} {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hra : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim)
    (hc : CRecOK ws lim o c) (hlim : lim ≤ ws.length) : areaWs e base = ws := by
  rcases hra with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl⟩
  · simp [areaWs]
  · have hews : e.ews ≠ [] := by
      intro h0; have := hr.et_pos; have := hr.et_le; rw [h0] at this; simp at this; omega
    have hrws : e.rws ≠ [] := by
      intro h0; have := hc.1; rw [h0] at hlim; simp at hlim; omega
    have hne := eb_ne_rb hm hews hrws
    simp [areaWs, Ne.symm hne]

/-- The environment's cells out of a call's memory. -/
theorem sat_env [XHost] {W : KView} {m : Mem 64} {A F R : SepProp} {S B : BitVec 64} {xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    (h : m ⊨ A ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xi ∗ F) ∗ R)) : m ⊨ EnvCells S xi.env ∗ anyHeap := by
  have e : A ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xi ∗ F) ∗ R) = EnvCells S xi.env ∗
      (A ∗ (((StoreCells2 B S xi.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S xi.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) xi.hs ∗
        (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B xi.kept) ∗ F) ∗ R)) := by
    unfold KCells
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B xi.env = EnvCells S xi.env from rfl]
    ac_rfl
  rw [e] at h
  exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

/-! ## Words and values in the stepper's forms -/

/-- `u32At` is `u32W`. -/
theorem u32At_eq (ws : List (BitVec 64)) (p m : Nat) : u32At ws p m = u32W ws (2 * p + m) := by
  unfold u32At u32W ConLecheX86.Prove.Store.fld
  have e1 : p + m / 2 = (2 * p + m) / 2 := by omega
  have e2 : m % 2 = (2 * p + m) % 2 := by omega
  rw [e1, e2]
  rfl

/-- A counted list at word `p` of an environment area, as a walk reads its elements. -/
theorem listAt_holds {e : EnvImg} {base : BitVec 64} {lim p : Nat} {L : List Handle}
    (hb : base = e.eb ∨ base = e.rb) (hlim : lim ≤ (areaWs e base).length)
    (hl : ListAt (areaWs e base) lim p L) (img : StoreImg2) {n : Nat} (hn : n ≤ L.length) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n L (KLoc.env base (2 * p + 1)) := by
  obtain ⟨hw, -, hc⟩ := hl
  refine ⟨hb, ?_, fun i hi => ?_⟩
  · unfold listWords at hw; omega
  · have := hc i (by omega)
    rw [u32At_eq] at this
    rw [show 2 * p + 1 + i = 2 * p + (i + 1) by omega, this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem slot_set (fr : List (BitVec 64)) (i j : Nat) (v : BitVec 64) :
    slot (fr.set i v) j = if i = j ∧ i < fr.length then v else slot fr j := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < fr.length
    · simp [h2]
    · simp [h2]
  · simp [h1]

theorem fb_toNat {t : MachineData} (h : 248 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat + 248 = t.regs.rsp.toBitVec.toNat := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega

theorem tag_byte_eq {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : ConLecheX86.Prove.Store.fld (hdrAt us w) 0 8 = tagOf (.e v)) :
    (BitVec.setWidth 8 (us.getD w 0#32)).toNat = tagOf (.e v) := by
  rw [F2.Prove.F5.Spine.tag_byte]; exact htag

theorem tag_ne7 {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : ConLecheX86.Prove.Store.fld (hdrAt us w) 0 8 = tagOf (.e v))
    (h : (BitVec.setWidth 8 (us.getD w 0#32) == 7#8) = false) : ∀ a b, v ≠ .forallE a b := by
  intro a b hab
  subst hab
  have e : BitVec.setWidth 8 (us.getD w 0#32) = 7#8 := BitVec.eq_of_toNat_eq (by rw [tag_byte_eq htag]; rfl)
  rw [e] at h
  exact absurd h (by decide)

theorem tag_eq7 {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : ConLecheX86.Prove.Store.fld (hdrAt us w) 0 8 = tagOf (.e v)) (h : BitVec.setWidth 8 (us.getD w 0#32) = 7#8) :
    ∃ a b, v = .forallE a b := by
  have h1 := tag_byte_eq htag
  rw [h] at h1
  cases v <;> simp [tagOf] at h1 <;> exact ⟨_, _, rfl⟩

/-- `movl 8(%r15,%rax,4), %eax` at a pi node `h`: unit `h + 2`, the body child. -/
theorem ld_hi {us : List (BitVec 32)} {r : BitVec 64} {w body : Nat} (hr : r.toNat = w)
    (hpk : us.getD (w + 2) 0#32 = BitVec.ofNat 32 body) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = body := by
  rw [hr, hpk]; exact F2.Prove.F5.Spine.unit_zext hb

/-- The call's arguments with another image, state, fuel and argument. -/
def re {V : KView} {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

/-- The ghost record at the entry block's end (the fields of later cuts arbitrary). -/
def g0 {V : KView} (xc : KImg V) (σc : RState) (φc : Nat) (fr : List (BitVec 64)) (sp : BitVec 64) (ro : Nat)
    (aws : List (BitVec 64)) (alim : Nat) : IRG V :=
  { xc, σc, φc, fr, sp, σ₁ := σc, ro, aws, alim, major := 0, cj := 0, usj := 0, cvj := default, cnP := 0, nF := 0,
    induct := 0, Cj := 0, baseJ := 0, H := 0, rl := default, rw := 0, margs := [], mb := 0, mvs := [], usL := [],
    cmpLvls := [], lb := 0, lvs := [] }

/-- The recursor's CREC from the call's fact: its area, its word offset, its record; the area's bytes may be
written (`EnvAcc`) and do not wrap (`EnvRep`). -/
theorem rec_area [XHost] {e : EnvImg} {c : CInfoH} {R base : BitVec 64} {st : Store} {fe : EnvV} {img : StoreImg2}
    (hr : EnvRep st fe img e) (hacc : EnvAcc e) (h : CRecAt e c R base) :
    ∃ o ws lim, ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim ∧ R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ WrOK base (8 * ws.length) := by
  obtain ⟨o, ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩⟩ := h
  · exact ⟨o, _, _, Or.inl ⟨rfl, rfl, rfl⟩, rfl, hc, hr.et_le, hr.eb_geom.2, hacc.1⟩
  · exact ⟨o, _, _, Or.inr ⟨rfl, rfl, rfl⟩, rfl, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), hacc.2.2.2⟩

/-- Opening the 216-byte frame as 27 words of some values, inside a step goal. -/
theorem wpS_open27 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {a : BitVec 64} {P F : SepProp} (hP : P ⊢ memRegion a 216 ∗ F)
    (h : ∀ fr : List (BitVec 64), fr.length = 27 → wpS p Q E s (SepProp.Satisfies ((a ↦₆₄* fr) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨fr, hfr, hm'⟩ := frame_open (Satisfies.mono hP hm)
  exact h fr hfr m hm'

/-! ## Reads the proof states itself, the CREC areas -/

/-- The model's argument `i` (`argsA`) is the buffer's cell `i`. -/
theorem argsA_getD (a : IRA) {i : Nat} (h : i < a.vs.length) : (argsA a).getD i 0 = (a.vs.getD i 0#32).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  simp [argsA, hs, Array.getD, h]

theorem argsA_size (a : IRA) : (argsA a).size = a.vs.length := by
  simp [argsA, hs]

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-- A narrow read inside a word: the field `fld`. -/
theorem sw_fld (v : BitVec 64) (k n : Nat) :
    (v >>> k).setWidth n = BitVec.ofNat n (ConLecheX86.Prove.Store.fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem rd_fld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w
      (BitVec.ofNat w.bits (ConLecheX86.Prove.Store.fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [sw_fld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

/-- The access check of such a load. -/
theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  omega

theorem rd_unit8 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)} {o : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hi : idx.toNat = o) (hb : o + 2 < us.length) :
    MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 8) .W32 (us.getD (o + 2) 0#32) :=
  MemRd.of_words32_ix (c := 8) rfl rfl (by omega) (by decide) h hb

/-- The access check of a load at unit `o` of a unit list at `a`. -/
theorem rdok_unit [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (4 * o))
    (hb : 4 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (4 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * o + c) (2 ^ 64)
  omega

theorem ix_addr4 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + BitVec.ofNat 64 (4 * n) = a + idx * 4#64 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

/-- **Where a CREC lies**: in ENV or in the overlay's record area, one word list `ws` at `base` either way. -/
theorem crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecA.any_here | exact ConLecheX86.Prove.F7.IotaRecA.any_last | apply ConLecheX86.Prove.F7.IotaRecA.any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecA.any_here | exact ConLecheX86.Prove.F7.IotaRecA.any_last | apply ConLecheX86.Prove.F7.IotaRecA.any_skip)

/-- **The recursor's area** (`RecArea`): one word list at `base`, as `crec_split`. -/
theorem area_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hc : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨hb, hw, hl⟩ | ⟨hb, hw, hl⟩ := hc
  · subst hb hw hl
    refine ⟨hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecA.any_here | exact ConLecheX86.Prove.F7.IotaRecA.any_last | apply ConLecheX86.Prove.F7.IotaRecA.any_skip)
  · subst hb hw hl
    refine ⟨hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecA.any_here | exact ConLecheX86.Prove.F7.IotaRecA.any_last | apply ConLecheX86.Prove.F7.IotaRecA.any_skip)

/-- The environment's cells inside the knot's cells. -/
theorem kcells_env [XHost] (W : KView) {S B : BitVec 64} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {P F A : SepProp}
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ∗ F) (hE : EnvCells S x.env ⊢ A ∗ anyHeap) :
    P ⊢ A ∗ anyHeap := by
  have h0 : KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ⊢ EnvCells S x.env ∗ anyHeap := by
    show StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvCells S x.env ∗ _ ∗ _ ⊢ _
    exact ConLecheX86.Prove.F7.IotaRecA.any_skip (ConLecheX86.Prove.F7.IotaRecA.any_skip ConLecheX86.Prove.F7.IotaRecA.any_here)
  exact ConLecheX86.Prove.F7.IotaRecA.any_chain (ConLecheX86.Prove.F7.IotaRecA.any_chain (SepProp.entails_trans hP ConLecheX86.Prove.F7.IotaRecA.any_here) h0) hE

/-- The arena's words inside the knot's cells. -/
theorem kcells_arena (V : KView) {S B : BitVec 64} {x : KImg V} {P F : SepProp}
    (hP : P ⊢ KCells V S B x ∗ F) : P ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ anyHeap := by
  have h0 : KCells V S B x ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ anyHeap := by
    show (X86WP.Heap.pointsToWords32 B x.img.us ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc]
    exact ConLecheX86.Prove.F7.IotaRecA.any_here
  exact ConLecheX86.Prove.F7.IotaRecA.any_chain (SepProp.entails_trans hP ConLecheX86.Prove.F7.IotaRecA.any_here) h0

/-- A constant node: its name is below `2^32` and is the low half of word 1. -/
theorem viewE_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h cj usj : Handle}
    (hv : st.viewE? h = some (.const cj usj)) :
    cj < 2 ^ 32 ∧ (img.us.getD (h + 2) 0#32).toNat = cj := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  have hn : (st.decodeN cj).isSome := by
    cases h1 : st.decodeN cj <;> cases h2 : st.decodeLs usj <;> simp_all [opt2]
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hn
  have hinv := ConLecheX86.Link.decodeN_inv hnm
  have hw : ∃ w, st.viewN? cj = some w := by
    cases nm with
    | anonymous => exact ⟨_, hinv⟩
    | str _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
    | num _ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
  obtain ⟨w, hw⟩ := hw
  have hnode := ConLecheX86.Link.node?_of_viewN hw
  have hc32 := (handle_bounds hok.wf hnode).2
  refine ⟨hc32, ?_⟩
  obtain ⟨ent, he, hne⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hne] at hf
  have hf' : u64At img.us (h + 2) = pack cj usj := hf
  have e1 : (img.us.getD (h + 2) 0#32).toNat = ConLecheX86.Prove.Store.fld (u64At img.us (h + 2)) 0 32 :=
    (fld_u64At_loU img.us (h + 2)).symm
  rw [e1, hf']
  simp only [ConLecheX86.Prove.Store.fld, pack, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc32]

theorem slot_set_ne {fr : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    slot (fr.set i v) j = slot fr j := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- `FrE` after a store into a slot that is not one of its own. -/
theorem fre_set [XHost] {a : IRA} {img : StoreImg2} {en : EnvImg} {fr : List (BitVec 64)} (h : FrE a img en fr)
    {i : Nat} (hi : 8 ≤ i) (hi' : i < 24) (v : BitVec 64) : FrE a img en (fr.set i v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h24, ⟨q, h25, hq⟩, h26⟩ := h
  have e : ∀ j, (j < 8 ∨ 24 ≤ j) → slot (fr.set i v) j = slot fr j := fun j hj => slot_set_ne (by omega)
  exact ⟨by rw [e 0 (by omega)]; exact h0, by rw [e 1 (by omega)]; exact h1, by rw [e 2 (by omega)]; exact h2,
    by rw [e 3 (by omega)]; exact h3, by rw [e 4 (by omega)]; exact h4, by rw [e 5 (by omega)]; exact h5,
    by rw [e 6 (by omega)]; exact h6, by rw [e 7 (by omega)]; exact h7, by rw [e 24 (by omega)]; exact h24,
    ⟨q, by rw [e 25 (by omega)]; exact h25, hq⟩, by rw [e 26 (by omega)]; exact h26⟩

/-- The arena's word count is at most `2^32`. -/
theorem ws_len_le {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : img.us.length ≤ 2 ^ 32 := by
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  omega

/-! ## The cuts -/

inductive Cut (V : KView) where
  | entry
  | peel (g : IRG V) (j h : Nat)
  | ca2 (g : IRG V)
  | none (g : IRG V)

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

def PeelPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (j h : Nat) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ g.sp = fb t ∧ g.σc = x.σ ∧ g.xc = x.x ∧ g.φc = x.φ ∧
    s.regs.rax.toBitVec.toNat = h ∧ s.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ x.a.mI + 1 ∧
    LiveE x.σ.store h ∧
    Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type = Red.peelPisS x.σ.store j h

def cuts : Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "iota_rec"
    | .peel .. => "iota_rec__peel"
    | .ca2 _ => "iota_rec__rule"
    | .none _ => "iota_rec__none"
  pre
    | .entry => fun s => s = t ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaRecC W K n).args x s ∧ (iotaRecC W K n).acc x s
    | .peel g j h => PeelPre W K n x t g j h
    | .ca2 _ => fun _ => True
    | .none _ => fun _ => True
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ BufCells x.a.buf x.a.vs ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .peel g _ _ => fun _ => SepProp.Satisfies (InMem W x R ra t g emp)
    | .ca2 g => fun s m => XA2 W K n x R ra t g 0 { s with dmem := m }
    | .none g => fun s m => XN W K n x R ra t g { s with dmem := m }
  meas
    | .entry => fun _ => x.a.mI + 3
    | .peel _ j _ => fun _ => j + 1
    | .ca2 _ => fun _ => 0
    | .none _ => fun _ => 0

/-- A give-up of `iota_rec`: a give-up target, `r14`, `r15`, DF, `Kept` as at the call, `R` in memory. -/
theorem post_end {st : MachineData} {pc : Int64} (ha : ConLecheX86.Prove.Exit.GiveUp pc)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : Post W K n x R ra t ⟨st, pc⟩ := by
  unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ha h14 h15 hdf hkept hm

/-- A callee's give-up is `iota_rec`'s. -/
theorem post_end_of {t' st : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t')
    (hm : st.dmem ⊨ anyHeap ∗ R) : Post W K n x R ra t ⟨st, pc⟩ := by
  unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) h h14 h15 hk hm

set_option maxHeartbeats 8000000 in
/-- **After `prepare_major` answered a constructor** (`.ctor e cj usj cvj nP nF ind`, `rdx` its CREC): the frame
words of the major, `cnP` (the CREC's word 3 low), `spine_len(e)` (`km`, the head `H`), the head's name `cj`
(word 1 low of `H`), the recursor's rule count and first rule (its CREC's word 4), up to the rule loop's head CA2
at `i = 0`. -/
theorem k_ctor {k : Nat} (hk : XInfixAt code k)
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s s1 : MachineData) (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat)
    (e cj usj : Handle) (cvj : CValH) (nP nF : Nat) (ind H0 : Handle)
    (hin : InPre W K n x t g s) (hsp : g.sp = fb t)
    (hps : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true)
    (hm1' : prepareMajorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules (x.a.vs.getD x.a.mI 0#32).toNat
      x.σ = .ok (.ctor e cj usj cvj nP nF ind, σ1))
    (hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x1 σ1) (hgeo1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1)
    (hext1 : x.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ x.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img)
    (hax' : s1.regs.rax.toBitVec.toNat = e) (hle' : LiveE σ1.store e)
    (hCR' : CRecAt x.x.env (.ctorInfo cvj nP nF ind) s1.regs.rdx.toBitVec s1.regs.rcx.toBitVec)
    (hH0 : Red.appFnS σ1.store e = some H0) (hvH0 : σ1.store.viewE? H0 = some (.const cj usj))
    (hind : IsName σ1.store ind) (hlps : ∀ p ∈ cvj.lps, IsName σ1.store p) :
    wpS ⸨prog|
      testq %rdx, %rdx
      je iota_rec__none
      movl %eax, %eax
      movq %rax, 64(%rbp)
      movq %rdx, 72(%rbp)
      movq %rcx, 80(%rbp)
      movl 24(%rdx), %ecx
      movq %rcx, 104(%rbp)
      movl %eax, %edi
      callq spine_len
      movq %rax, 128(%rbp)
      movq %rdx, 88(%rbp)
      movl 8(%r15,%rdx,4), %edx
      movq 0(%rbp), %rax
      movl 32(%rax), %ecx
      movl 36(%rax), %esi
      movq 8(%rbp), %rdi
      leaq (%rdi,%rsi,8), %rsi⸩
      (fun s' => Runs (Host.addrOf (k + List.length b0 + List.length b1)) s'
        ((cuts W K n x R ra t).Tgt (Post W K n x R ra t) (0 + 1 + 1)))
      (fun a s' => Runs a s' ((cuts W K n x R ra t).Tgt (Post W K n x R ra t) (0 + 1 + 1)))
      (afterCall s s1)
      (SepProp.Satisfies (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 ∗ KnotWords x.S x.lim φ1 x.e ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (s.regs.rbp.toBitVec ↦₆₄* g.fr) ∗
        BufCells x.a.buf x.a.vs ∗ Saved t ra ∗ R)) := by
  obtain ⟨hT, hbp, hspr, h14', h15', hdf, hkept, hal, hlo', hsf, hrep, hgeo, hext, hφ, hext_pk, hfrl, hfe, hra⟩ := id hin
  obtain ⟨halt, hdft, hargs, hacc0, hlimt⟩ := id hT
  obtain ⟨⟨h14, h15, hregs, hrepx, hφn, hφt, hlo, hneed⟩, hxi⟩ := id hargs
  obtain ⟨hacc, hxacc, harea⟩ := id hacc0
  obtain ⟨hdi, hsi, hdx, hcx, h8, h9, hbuf, hlsl, hmI, hc, hty, hrn, hcn, hfl⟩ := id hregs
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14
  have h248 : 248 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  have hfb := fb_toNat h248
  have hfbn : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 248 := by omega
  have hFW : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecA.frame_wr harea hfb (by omega)
  have hA8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hspr, hsp, show fb t - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 256 by unfold fb; bv_omega]
    exact harea.below (by unfold cStackSlack at hlo; omega)
  have hgA : (argsA x.a).getD x.a.mI 0 = (x.a.vs.getD x.a.mI 0#32).toNat := argsA_getD x.a (by omega)
  have he1 : x1.env = x.x.env := hgeo1.2.2.1
  have hrE : EnvRep σ1.store x.fe x1.img x.x.env := by rw [← he1]; exact hrep1.2.2.1.1
  have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1
  have heA : EnvAcc x.x.env := hacc.2.2.1
  xrun hk
  ·
    rename_i hz
    exact absurd hz (ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrE hCR')
  have he32 : e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hle'
  obtain ⟨wsJ, limJ, oJ, hJr, hJok, hJlim, hJw, hJg, hJE⟩ := crec_split hCR' hrE heA
  have hJ6 : oJ + 6 ≤ limJ := hJok.1
  obtain ⟨-, -, hnPw, -⟩ := hJok.2.2.2.2
  have hJE1 : EnvCells x.S x1.env ⊢ (s1.regs.rcx.toBitVec ↦₆₄* wsJ) ∗ anyHeap := by rw [he1]; exact hJE _
  have hrdJ : RdOK (s1.regs.rdx.toBitVec + BitVec.ofNat 64 24) 4 := rdok_fld hJw hJr (by omega) (by omega)
  refine wpS_rd (rd_fld (j := 3) (b := 0) (c := 24) (w := .W32)
    (kcells_env W (S := x.S) (B := x.B) (x := x1) (by xent) hJE1) hJr rfl (by decide) (by omega))
    (fun hrJ => ?_)
  xrun hk
  refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F2) (by xtgt) hsl x x1 σ1 φ1 emp e ?hmem2 hS14 hB15
    ?hrdi2 hle' hrep1 hacc1 hA8 ?hlo2 ?hal2 ?hdf2 ?hret2
  case hmem2 =>
    simp only [KAt]
    xent
  case hrdi2 =>
    simp only [BitVec.toNat_setWidth, hax']
    rw [Nat.mod_eq_of_lt he32]
    exact Nat.mod_eq_of_lt (Nat.lt_trans he32 (by decide))
  case hlo2 =>
    show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hspr, hsp, hfbn]; unfold cStackSlack at hlo; omega
  case hal2 =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hspr]; exact hal
  case hdf2 => first | rfl | exact hdf
  case hret2 =>
    rintro s2 ⟨km, hh, hna, hfn, hrax2, hrdx2, hhl⟩
    simp only [KAt]
    have hH : hh = H0 := Option.some.inj (hfn.symm.trans hH0)
    have hvH : σ1.store.viewE? hh = some (.const cj usj) := by rw [hH]; exact hvH0
    have hrdx2' : s2.regs.rdx.toBitVec.toNat = hh := hrdx2
    have hrax2' : s2.regs.rax.toBitVec.toNat = km := hrax2
    xrun hk
    generalize hF2 : List.set _ 11 _ = fr2 at *
    have hfr2 : fr2.length = 27 := by rw [← hF2]; simp only [List.length_set, hfrl]
    obtain ⟨hcj32, hcjw⟩ := viewE_const hrep1.1 hvH
    have hspan : hh + 3 ≤ x1.img.us.length := viewE_span hrep1.1 hvH
    have hwl : x1.img.us.length ≤ 2 ^ 32 := ws_len_le hrep1.1
    have hB1 : WrOK x.B (4 * x1.img.us.length) := hacc1.1.2.1
    have ha0 : s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64 = x.B + BitVec.ofNat 64 (4 * hh) := by
      rw [hB15]; exact (ix_addr4 _ _ _ hrdx2').symm
    have hrd1 : RdOK (s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64 + BitVec.ofNat 64 8) 4 :=
      rdok_unit hB1 ha0 (by omega) (by omega)
    refine wpS_rd (rd_unit8 (a := s.regs.r15.toBitVec) (us := x1.img.us) (F := anyHeap)
      (by rw [hB15]; exact kcells_arena _ (x := x1) (S := x.S) (B := x.B) (by xent)) hrdx2' (by omega))
      (fun hrH => ?_)
    xrun hk
    obtain ⟨hRA, hRr, hco⟩ := hra
    obtain ⟨hlimA, hwA, hgA2, hEA⟩ := area_split hRA hrE heA
    have hEA1 : EnvCells x.S x1.env ⊢ (x.a.base ↦₆₄* g.aws) ∗ anyHeap := by rw [he1]; exact hEA _
    have hco6 : g.ro + 6 ≤ g.alim := hco.1
    obtain ⟨-, -, -, -, hrlw, -⟩ := hco.2.2.2.2
    have hs0 : fr2.getD 0 0#64 = x.a.base + BitVec.ofNat 64 (8 * g.ro) := by
      rw [← hF2]
      show slot _ 0 = _
      simp (config := { decide := true }) only [slot_set, List.length_set, hfrl, and_true, ite_false]
      rw [hfe.1, hRr]
    have hrR1 : RdOK (fr2.getD 0 0#64 + BitVec.ofNat 64 32) 4 := rdok_fld hwA hs0 (by omega) (by omega)
    refine wpS_rd (rd_fld (j := 4) (b := 0) (c := 32) (w := .W32)
      (kcells_env W (S := x.S) (B := x.B) (x := x1) (by xent) hEA1) hs0 rfl (by decide) (by omega))
      (fun hrr1 => ?_)
    xrun hk
    have hrR2 : RdOK (fr2.getD 0 0#64 + BitVec.ofNat 64 36) 4 := rdok_fld hwA hs0 (by omega) (by omega)
    refine wpS_rd (rd_fld (j := 4) (b := 4) (c := 36) (w := .W32)
      (kcells_env W (S := x.S) (B := x.B) (x := x1) (by xent) hEA1) hs0 rfl (by decide) (by omega))
      (fun hrr2 => ?_)
    xrun hk
    xcut (Cut.ca2 { g with
      xc := x1, σc := σ1, φc := φ1, fr := fr2, σ₁ := σ1, major := e, cj := cj, usj := usj,
      cvj := cvj, cnP := nP, nF := nF, induct := ind, Cj := s1.regs.rdx.toBitVec, baseJ := s1.regs.rcx.toBitVec,
      H := hh })
    all_goals try omega
    all_goals try trivial
    case mem =>
      have hs1 : fr2.getD 1 0#64 = x.a.base := by
        rw [← hF2]
        show slot _ 1 = _
        simp (config := { decide := true }) only [slot_set, List.length_set, hfrl, and_true, ite_false]
        exact hfe.2.1
      unfold XA2
      refine ⟨?_, ?_, ⟨hCR', hle', hfn, hvH⟩, ⟨hcj32, hind, hlps⟩, hsp, rfl, hps, ?_, Nat.zero_le _, ?_, ?_, ?_,
        fun rl hrl => absurd hrl (by simp), ?_⟩
      · unfold InPre
        refine ⟨hT, hbp, hspr, h14', h15', by first | rfl | exact hdf, hkept, hal, hlo', hsf, hrep1, hgeo1, hext1, hφ1, hext1_pk,
          hfr2, ?_, ⟨hRA, hRr, hco⟩⟩
        show FrE x.a x.x.img x.x.env fr2
        rw [← hF2]
        exact fre_set (fre_set (fre_set (fre_set (fre_set (fre_set hfe (by omega) (by omega) _) (by omega) (by omega) _)
          (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
      · show (slot fr2 8).toNat = e ∧ slot fr2 9 = s1.regs.rdx.toBitVec ∧ slot fr2 10 = s1.regs.rcx.toBitVec ∧
          (slot fr2 11).toNat = hh ∧ (slot fr2 13).toNat = nP ∧ Red.numArgsS σ1.store e 0 = some (slot fr2 16).toNat
        rw [← hF2]
        simp (config := { decide := true }) only [slot_set, List.length_set, hfrl, and_true, ite_true, ite_false]
        refine ⟨?_, by trivial, by trivial, hrdx2', ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth, hax']
          rw [Nat.mod_eq_of_lt he32]
          exact Nat.mod_eq_of_lt (Nat.lt_trans he32 (by decide))
        · have h0 : ConLecheX86.Prove.Store.fld (wsJ.getD (oJ + 3) 0#64) 0 32 = nP := hnPw
          have hl := ConLecheX86.Prove.F7.IotaRecA.fld32_lt (wsJ.getD (oJ + 3) 0#64) 0
          rw [h0] at hl
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h0, Nat.mod_eq_of_lt hl]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hl (by decide))
        · rw [hrax2']; exact hna
      · rw [hgA]; exact hm1'
      ·
        have h0 : ConLecheX86.Prove.Store.fld (g.aws.getD (g.ro + 4) 0#64) 0 32 = x.a.rules.length := hrlw
        have hl := ConLecheX86.Prove.F7.IotaRecA.fld32_lt (g.aws.getD (g.ro + 4) 0#64) 0
        rw [h0] at hl
        show (BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (g.aws.getD (g.ro + 4) 0#64) (8 * 0) 32))).toNat = x.a.rules.length - 0
        rw [Nat.mul_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h0, Nat.mod_eq_of_lt hl, Nat.sub_zero]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hl (by decide))
      ·
        have hl := ConLecheX86.Prove.F7.IotaRecA.fld32_lt (g.aws.getD (g.ro + 4) 0#64) 32
        show fr2.getD 1 0#64 + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (g.aws.getD (g.ro + 4) 0#64) 32 32)) * 8#64 =
          x.a.base + BitVec.ofNat 64 (8 * (ConLecheX86.Prove.Store.fld (g.aws.getD (g.ro + 4) 0#64) 32 32 + 2 * 0))
        rw [hs1]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      ·
        show (BitVec.setWidth 64 (x1.img.us.getD (hh + 2) 0#32)).toNat = cj
        rw [BitVec.toNat_setWidth, hcjw]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hcj32 (by decide))
      · show _ ⊨ InMem W x R ra t _ emp
        unfold InMem Frame
        dsimp only
        rw [← hbp, ← hspr]
        simp only [emp_sepConj]
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_peel {k : Nat} (hk : XInfixAt code k)
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (j h : Nat) :
    (cuts W K n x R ra t).Region (Post W K n x R ra t) (.peel g j h) := by
  xenter hk
  obtain ⟨hin, hsp, hσc, hxc, hφc, hrax, hrcx, hj1, hjm, hlive, hpeel⟩ := hpre
  obtain ⟨hT, hbp, hspr, h14', h15', hdf, hkept, hal, hlo', hsf, hrep, hgeo, hext, hφ, hext_pk, hfrl, hfe, hra⟩ := id hin
  obtain ⟨halt, hdft, hargs, hacc0, hlimt⟩ := id hT
  obtain ⟨⟨h14, h15, hregs, hrepx, hφn, hφt, hlo, hneed⟩, hxi⟩ := id hargs
  obtain ⟨hacc, hxacc, harea⟩ := id hacc0
  obtain ⟨hdi, hsi, hdx, hcx, h8, h9, hbuf, hlsl, hmI, hc, hty, hrn, hcn, hfl⟩ := id hregs
  rw [hxc, hσc] at hrep
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14
  have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS := hacc.1.state
  rw [← hS14] at hS
  have h248 : 248 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  have hfb := fb_toNat h248
  have hFW : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecA.frame_wr harea hfb (by omega)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hrb : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have h3 : g.fr.getD 3 0#64 = x.a.buf := hfe.2.2.2.1
  have h6 : (g.fr.getD 6 0#64).toNat = x.a.mI := hfe.2.2.2.2.2.2.1
  have hBR : RdOK (g.fr.getD 3 0#64) (4 * x.a.vs.length) := h3 ▸ hxacc
  unfold InMem KCells StoreCells2 Frame
  rw [hxc, ← hB15, ← hbp, ← h3, ← hspr, hφc]
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  rw [← hS14]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  xrun hk
  ·
    rename_i hne
    rw [hrax] at hne
    have hnf := tag_ne7 htag hne
    have hpf : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = false := by
      rw [hpeel]
      unfold Red.peelPisS
      rw [hv]
      cases v with
      | forallE a b => exact absurd rfl (hnf a b)
      | _ => rfl
    xcut (Cut.none g)
    all_goals try omega
    all_goals try trivial
    case mem =>
      unfold XN
      refine ⟨hin, ?_, ?_⟩
      · rw [hσc]; exact run_peel_fail hpf
      · rw [show (fb t).toNat - g.sp.toNat = 0 by rw [hsp]; omega, memRegion_zero]
        unfold InMem KCells StoreCells2 Frame
        rw [hxc, ← hB15, ← hbp, ← h3, ← hspr, hφc]
        simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        rw [← hS14]
        xsep hm
  ·
    rename_i h7 hr1
    rw [hrax] at h7
    obtain ⟨dom, body, rfl⟩ := tag_eq7 htag h7
    have hpk : x.x.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 body := hfl1.2
    obtain ⟨hdw, hbw, hld, hlb⟩ := ConLecheX86.Prove.F7.IotaRecA.forall_kids2 hrep.1.wf hv
    have hj2 : j' ≠ 0 := by
      intro h0; subst h0
      have : s.regs.rcx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hrcx]; rfl)
      rw [this] at hr1; exact absurd hr1 (by decide)
    xcut (Cut.peel g j' body)
    case pre =>
      unfold PeelPre
      refine ⟨hin, hsp, hσc, hxc, hφc, ?_, ?_, by omega, by omega, hlb, ?_⟩
      · exact ld_hi hrax hpk (Nat.lt_trans hbw hh32)
      · show (s.regs.rcx.toBitVec - 1#64).toNat = j'
        rw [BitVec.toNat_sub, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hpeel]
        show (match x.σ.store.viewE? h with
          | some (.forallE _ b) => Red.peelPisS x.σ.store j' b
          | _ => none) = _
        rw [hv]
    case meas => omega
    case mem =>
      unfold InMem KCells StoreCells2 Frame
      rw [hxc, ← hB15, ← hbp, ← h3, ← hspr, hφc]
      simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
      rw [← hS14]
      xsep hm
  ·
    rename_i h7 hr1
    rw [hrax] at h7
    obtain ⟨dom, body, rfl⟩ := tag_eq7 htag h7
    have hj0 : j' = 0 := by
      have := congrArg BitVec.toNat hr1; rw [hrcx] at this; simp at this; omega
    subst hj0
    have hps : (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true := by
      rw [hpeel]
      show (match x.σ.store.viewE? h with
        | some (.forallE _ b) => Red.peelPisS x.σ.store 0 b
        | _ => none).isSome = true
      rw [hv]; rfl
    have hm6 : (g.fr.getD 6 0#64).toNat < x.a.vs.length := by omega
    have hadr : g.fr.getD 3 0#64 + BitVec.ofNat 64 (4 * (g.fr.getD 6 0#64).toNat) =
        g.fr.getD 3 0#64 + g.fr.getD 6 0#64 * 4#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hrd4 : RdOK (g.fr.getD 3 0#64 + g.fr.getD 6 0#64 * 4#64) 4 := by
      rw [← hadr]
      refine hBR.within ?_
      rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      have := hbuf.2.2.1; omega
    unfold BufCells
    rw [words32_cell (g.fr.getD 3 0#64) x.a.vs (g.fr.getD 6 0#64).toNat hm6, hadr]
    xrun hk
    have hA8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      rw [hspr, hsp, show fb t - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 256 by unfold fb; bv_omega]
      exact harea.below (by unfold cStackSlack at hlo; omega)
    have hfbn : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 248 := by omega
    have hmv : x.a.vs.getD x.a.mI 0#32 ∈ x.a.vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    xcallKX2 hpm with (re x x.x x.σ x.φ
      (⟨x.a.R, x.a.base, (x.a.vs.getD x.a.mI 0#32).toNat, x.a.d, x.a.c, x.a.cv, x.a.mI, x.a.rP, x.a.isK,
        x.a.rules, x.x.env⟩ : MTA)) (frame := F1)
    case hmem =>
      simp only [KAt, re, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← hS14, ← hB15]
      xent
    case h14 => exact hS14
    case h15 => exact hB15
    case hregs =>
      refine ⟨hfe.1, hfe.2.1, ?_, hfe.2.2.2.2.2.1, hbuf.2.2.2 _ hmv, hrn⟩
      show (BitVec.setWidth 64 (x.a.vs.getD (g.fr.getD 6 0#64).toNat 0#32)).toNat = (x.a.vs.getD x.a.mI 0#32).toNat
      rw [h6, BitVec.toNat_setWidth]; omega
    case hxi => exact ⟨rfl, hxi⟩
    case hrep => exact hrepx
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hlo
    case hneed =>
      show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hspr, hsp, hfbn]; unfold cStackSlack at hlo; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact hA8
    case hal => rw [hspr]; exact hal
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (post_end_of W K n x R ra t hg' (by rw [callEntry_r14]; exact h14')
        (by rw [callEntry_r15]; exact h15') hkept (ConLecheX86.Prove.F7.IotaRecA.any_drop hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨mv, en'⟩ := v1
      obtain ⟨hm1', hen⟩ := withEn_ok.mp hm1
      subst hen
      clear hm1
      simp only [re] at hm1' hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, re]
      have hmIa : x.a.mI < (argsA x.a).size := by rw [argsA_size]; omega
      have hgA : (argsA x.a).getD x.a.mI 0 = (x.a.vs.getD x.a.mI 0#32).toNat := argsA_getD x.a (by omega)
      have he1 : x1.env = x.x.env := hgeo1.2.2.1
      have hrE : EnvRep σ1.store x.fe x1.img x.x.env := by rw [← he1]; exact hrep1.2.2.1.1
      have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1
      have heA : EnvAcc x.x.env := hacc.2.2.1
      cases mv with
      | stuck e =>
        obtain ⟨-, -, hdz⟩ := hres1
        xrun hk
        xcut (Cut.none { g with xc := x1, σc := σ1, φc := φ1 })
        all_goals try omega
        all_goals try trivial
        case mem =>
          unfold XN
          refine ⟨?_, ?_, ?_⟩
          · unfold InPre
            exact ⟨hT, hbp, hspr, h14', h15', by first | rfl | exact hdf, hkept, hal, hlo', hsf, hrep1, hgeo1, hext1,
              hφ1, hext1_pk, hfrl, hfe, hra⟩
          · show theRun W K n x x.σ = .ok (none, σ1)
            unfold theRun
            exact run_stuck hps hmIa (by rw [hgA]; exact hm1')
          · show _ ⊨ InMem W x R ra t { g with xc := x1, σc := σ1, φc := φ1 }
              (memRegion g.sp ((fb t).toNat - g.sp.toNat))
            rw [show (fb t).toNat - g.sp.toNat = 0 by rw [hsp]; omega, memRegion_zero]
            unfold InMem Frame
            dsimp only
            rw [← hbp, ← hspr, ← h3]
            unfold BufCells
            rw [words32_cell (g.fr.getD 3 0#64) x.a.vs (g.fr.getD 6 0#64).toNat hm6, hadr]
            simp only [emp_sepConj]
            xsep hm
      | ctor e cj usj cvj nP nF ind =>
        obtain ⟨hax, hle, hCR, ⟨H0, hH0, hvH0⟩, hind, hlps⟩ := hres1
        intro m hm
        refine k_ctor W K n x R ra t hk hsl g s s1 σ1 x1 φ1 e cj usj cvj nP nF ind H0 hin hsp hps hm1' hrep1 hgeo1
          hext1 hφ1 hext1_pk hax hle hCR hH0 hvH0 hind hlps m ?_
        unfold BufCells
        rw [← h3, words32_cell (g.fr.getD 3 0#64) x.a.vs (g.fr.getD 6 0#64).toNat hm6, hadr]
        xsep hm

theorem r_ca2 (hA2 : ∀ g i s, XA2 W K n x R ra t g i s →
      Runs (Kraken.Labels.label! "iota_rec__rule") s (Post W K n x R ra t)) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region (Post W K n x R ra t) (.ca2 g) := by
  intro s _ m hm
  exact Runs.mono (hA2 g 0 { s with dmem := m } hm) (fun st h => Or.inl h)

theorem r_none (hN : ∀ g s, XN W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t)) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region (Post W K n x R ra t) (.none g) := by
  intro s _ m hm
  exact Runs.mono (hN g { s with dmem := m } hm) (fun st h => Or.inl h)

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) :
    (cuts W K n x R ra t).Region (Post W K n x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hsaved, hdf, hkept, hal, hargs, hacc0⟩ := hpre
  subst hst
  obtain ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩, hxi⟩ := id hargs
  obtain ⟨hacc, hxacc, harea⟩ := id hacc0
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  have hmE := sat_env hmem
  simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14] at hS
  xrun hk
  case ht =>
    xend
    exact post_end W K n x R ra s ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (ConLecheX86.Prove.F7.IotaRecA.to_any2 hm)
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h248 : x.lo.toNat + 248 ≤ s.regs.rsp.toBitVec.toNat := by
      have : cStackSlack = 1048576 := rfl; omega
    obtain ⟨hfrR, hfrW⟩ := harea.guard h248
    rw [frame248 h248]
    refine wpS_open27 (a := s.regs.rsp.toBitVec - 248#64) (F := ?Ff) ?hP ?hw
    case hP => xent
    intro fr hfr
    obtain ⟨hdi, hsi, hdx, hcx, h8, h9, hbuf, hlsl, hmI, hc, hty, hrn, hcn, hfl⟩ := id hregs
    obtain ⟨o, ws, lim, hRA, hR, hco, hlimw, hgeo, hW⟩ := rec_area hrep.2.2.1.1 heA hxi
    have hAW : areaWs x.x.env x.a.base = ws := areaWs_eq hmE hrep.2.2.1.1 hRA hco hlimw
    obtain ⟨Rest, hsplit⟩ := envCells_split (S := s.regs.r14.toBitVec) hRA
    erw [ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
    have ho6 : o + 6 ≤ lim := hco.1
    rw [hsplit, ConLecheX86.Prove.F7.IotaRecA.words_at_drop x.a.base ws o (by omega), ← hR, ← hdi]
    have hlen : 6 ≤ (ws.drop o).length := by rw [List.length_drop]; omega
    have hRW : WrOK s.regs.rdi.toBitVec 48 := hW.within (by
      rw [hdi, hR, bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hB : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hsA.2.1
    obtain ⟨L, hL, hLl⟩ : ∃ L, x.σ.store.viewLs? x.a.us = some L ∧ L.length = x.a.cv.lps.length := by
      simp only [Store.lsLen?, Option.map_eq_some_iff] at hlsl; exact hlsl
    obtain ⟨hus1, hus2, hus3, hus4, hus5, -⟩ := ls_facts hrep.1 hL
    have hub : s.regs.rdx.toBitVec.toNat + 2 < x.x.img.us.length := by omega
    xrun hk
    rename_i v hv
    generalize hF : List.set _ 26 _ = fr' at hv ⊢
    xcut (Cut.peel (g0 x.x x.σ x.φ fr' (s.regs.rsp.toBitVec - 248#64) o ws lim) (x.a.mI + 1) x.a.cv.type)
    case pre =>
      obtain ⟨-, hbit, hmIw, hrPw, -, -⟩ := hco.2.2.2.2
      have hlps := hco.2.2.1
      have htyw := hco.2.2.2.1
      have hsp248 : (s.regs.rsp.toBitVec - 248#64).toNat = s.regs.rsp.toBitVec.toNat - 248 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hm32 : x.a.mI < 2 ^ 32 := by rw [← hmIw]; exact ConLecheX86.Prove.F7.IotaRecA.fld32_lt _ _
      have hFE : FrE x.a x.x.img x.x.env fr' := by
        rw [← hF]
        unfold FrE
        simp (config := { decide := true }) only [slot_set, List.length_set, hfr, and_true, ite_true, ite_false]
        refine ⟨hdi, hsi, hdx, hcx, h8, h9, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ConLecheX86.Prove.F7.IotaRecA.zx_lo, ConLecheX86.Prove.F7.IotaRecA.getD_drop0]; exact hmIw
        · rw [ConLecheX86.Prove.F7.IotaRecA.zx_hi, ConLecheX86.Prove.F7.IotaRecA.getD_drop0]; exact hrPw
        · rw [ConLecheX86.Prove.F7.IotaRecA.getD_drop0, Nat.add_zero]; exact ConLecheX86.Prove.F7.IotaRecA.setne_isK hbit
        · refine ⟨2 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32 + 1, ?_, ?_⟩
          · rw [ConLecheX86.Prove.F7.IotaRecA.getD_drop0, hsi, ConLecheX86.Prove.F7.IotaRecA.ks_addr]; rfl
          · exact listAt_holds (hRA.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) (by rw [hAW]; exact hlimw)
              (by rw [hAW]; exact hlps) _ (Nat.le_refl _)
        · have hc := ls_count_unit hus5 (by omega)
          rw [hLl, ← hdx] at hc
          exact hc
      subst hF
      have hv6 : v.toNat = x.a.mI := by rw [← hv]; exact hFE.2.2.2.2.2.2.1
      unfold PeelPre InPre EntryT
      refine ⟨⟨⟨hal, hdf, hargs, hacc0, hlim⟩, rfl, rfl, rfl, rfl, hdf, hkept, ?_, ?_, Nat.le_refl _, hrep,
        ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, ?_, hFE, hRA, hR, hco⟩, rfl, rfl, rfl, rfl, ?_, ?_, by omega,
        by omega, ConLecheX86.Prove.F7.IotaRecA.live_of_decode hty, rfl⟩
      · show (s.regs.rsp.toBitVec - 248#64).toNat % 16 = 0
        rw [hsp248]; omega
      · show x.lo.toNat ≤ (s.regs.rsp.toBitVec - 248#64).toNat
        rw [hsp248]; omega
      · simp only [g0, List.length_set, hfr]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop o ws).getD 2 0#64))).toNat = x.a.cv.type
        rw [ConLecheX86.Prove.F7.IotaRecA.zx_lo, ConLecheX86.Prove.F7.IotaRecA.getD_drop0]; exact htyw
      · show (v + 1#64).toNat = x.a.mI + 1
        rw [BitVec.toNat_add, hv6]; simp only [BitVec.toNat_ofNat]; omega
    case mem =>
      unfold InMem KCells Frame Saved fb
      simp only [g0, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
      rw [← h14, ← h15]
      erw [ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
      rw [hsplit, ConLecheX86.Prove.F7.IotaRecA.words_at_drop x.a.base ws o (by omega), ← hR, ← hdi]
      xsep hm
    case meas => omega

/-- **Region A of `iota_rec`** (the entry to CA2 or none): for the code at `k`, given the contracts of
`prepare_major` and `spine_len`, and the runs from CA2 and from none
(`iota_rec__none`), every run from the function's entry in the call state `t` reaches the contract's outcome. -/
theorem regionA {k : Nat} (hk : XInfixAt code k)
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hA2 : ∀ g i s, XA2 W K n x R ra t g i s →
      Runs (Kraken.Labels.label! "iota_rec__rule") s (Post W K n x R ra t))
    (hN : ∀ g s, XN W K n x R ra t g s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t))
    (h : Entry W K n x R ra t t) : Runs (Kraken.Labels.label! "iota_rec") t (Post W K n x R ra t) := by
  obtain ⟨-, hsv, hdf, hkp, hal, hargs, hacc, hmem⟩ := h
  exact (cuts W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K n x R ra t hk
      | .peel g j h => r_peel W K n x R ra t hk hpm hsl g j h
      | .ca2 g => r_ca2 W K n x R ra t hA2 g
      | .none g => r_none W K n x R ra t hN g)
    .entry rfl ⟨rfl, hsv, hdf, hkp, hal, hargs, hacc⟩ hmem

end Region

end ConLecheX86.F2.Prove.F7.IotaRecA
