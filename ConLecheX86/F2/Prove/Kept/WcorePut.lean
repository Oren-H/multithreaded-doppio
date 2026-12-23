import ConLecheX86Text.Version14
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.XPutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.WcorePutProbe
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.CtPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Kept.CtPut (frame48)
open ConLecheX86.Prove.Exit (GiveUpAt kept_trans)

namespace ConLecheX86.F2.Prove.Kept.WcorePut
open_if_ns ConLecheX86.Prove.Kept.WcorePut ConLecheX86.Prove.Kept ConLecheX86.Prove

/-- The ghost values of a call: `kr_fresh`'s, the X-map image, the tower, the key, the value. -/
structure Args where
  fx : FArgs
  t : XImg
  e : Bool
  /-- The key, as a `Nat` (`fx.h` is a `Handle`). -/
  h : Nat
  v : Nat
  l : LImg
  m : SideImg

/-- The ghost of the tail call in the eager tower: `kr_x_put` with the whnfCore memo (2). The value register
`rdx` is `movl %esi, %edx`, the zero extension of `esi`, so the callee's `q` is determined by `v` and is not a
ghost of this call. -/
def Args.xp (x : Args) : XPut.Args :=
  ⟨x.fx, x.t, true, x.h, 2, x.v, x.l, BitVec.ofNat 64 x.v⟩

def wImg (x : Args) (img : StoreImg2) : StoreImg2 :=
  if smallU img.us x.h then img else { img with us := putT2 img.us x.h x.v }

/-- The store and image after. Eager: `kr_x_put`'s. Plain: as `kr_type_put`, with the high half. -/
def Post (x : Args) (st' : Store) (img' : StoreImg2) : Prop :=
  if x.e then XPut.Post x.xp st' img'
  else if nres x.fx.img.us x.h then
    ∃ img1, freshStore x.fx.st x.fx.V x.fx.h = some st' ∧ StoreImgOK2 st' img1 ∧ FreshWords x.fx.st x.fx.img img1 ∧
      img' = (if nres img1.us x.h then img1 else wImg x img1)
  else st' = x.fx.st ∧ img' = wImg x x.fx.img

def mAfter (x : Args) (img' : StoreImg2) : SideImg :=
  if x.e then x.m else if nres img'.us x.h then x.m else if smallU img'.us x.h then sidePut x.m x.h x.v else x.m

/-- The X-map after: `kr_x_put`'s in the eager tower, unchanged in the plain one. -/
def tAfter (x : Args) (img' : StoreImg2) : XImg :=
  if x.e then XPut.xAfter x.xp img' else x.t

def lAfter (x : Args) (img' : StoreImg2) : LImg :=
  if x.e then XPut.lAfter x.xp img'
  else if nres img'.us x.h = true ∧ x.fx.ovl ≠ 0#64 then x.l.put 7 x.h (BitVec.ofNat 64 x.v) else x.l

/-- T15 is untouched when the key's bit is clear in the image after. -/
theorem lAfter_clear {x : Args} {img' : StoreImg2} (he : x.e = false) (hn : nres img'.us x.h = false) :
    lAfter x img' = x.l := by
  simp only [lAfter, he, Bool.false_eq_true, ↓reduceIte, hn, false_and]

theorem lAfter_out {x : Args} {img' : StoreImg2} (he : x.e = false) (hz : x.fx.ovl = 0#64) :
    lAfter x img' = x.l := by
  simp only [lAfter, he, Bool.false_eq_true, ↓reduceIte, hz, ne_eq, not_true_eq_false, and_false]

theorem lAfter_lm {x : Args} {img' : StoreImg2} (he : x.e = false) (hn : nres img'.us x.h = true)
    (hz : x.fx.ovl ≠ 0#64) : lAfter x img' = x.l.put 7 x.h (BitVec.ofNat 64 x.v) := by
  simp only [lAfter, he, Bool.false_eq_true, ↓reduceIte, hn, ne_eq, hz, not_false_eq_true, and_self]

/-- The text's 12-byte test (`movzbl`, `subl $5`, `cmpl $2`, `jbe`): the jump is NOT taken exactly when the tag is
not 5, 6 or 7. -/
theorem tag_ult (us : List (BitVec 32)) (j : Nat) :
    (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) - 5#32) = !smallU us j := by
  unfold smallU
  generalize us.getD j 0#32 = u
  have hb : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
    simp only [BitVec.toNat_setWidth]; omega
  rw [BitVec.ult, BitVec.toNat_sub, hb]
  have := Nat.mod_lt u.toNat (show 0 < 256 by decide)
  by_cases h1 : 5 ≤ u.toNat % 256 <;> by_cases h2 : u.toNat % 256 ≤ 7 <;> simp [h1, h2] <;> omega

/-- Clearing bit 10 leaves the tag byte. -/
theorem and_nres_low (u : BitVec 32) : (u &&& ~~~1024#32).toNat % 256 = u.toNat % 256 := by
  rw [BitVec.toNat_and]
  have e : (~~~1024#32 : BitVec 32).toNat = 4294966271 := by decide
  rw [e, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_assoc]
  congr 1

/-- `kr_fresh` keeps every tag byte (it clears bit 10 of header units only). -/
theorem freshW_small {st : Store} {us us1 : List (BitVec 32)} (hf : ConLecheX86.F2.Prove.Kept.Fresh.FreshW st us us1)
    (h : Nat) : smallU us1 h = smallU us h := by
  unfold smallU
  rcases hf.2 h with e | ⟨_, e⟩
  · rw [e]
  · rw [e, and_nres_low]

/-- The write's unit `h + 5` lies in the arena when the live expression node `h` is not 12 bytes: such a node takes
`2 * words ≥ 6` units (`live_facts2`, the first pilot's view fact). -/
theorem bound5 {st : Store} {img : StoreImg2} {h : Nat} (hok : StoreImgOK2 st img) (hd : (st.decodeE h).isSome)
    (hs : smallU img.us h = false) : h + 5 < img.us.length := by
  obtain ⟨v, hv⟩ := ConLecheX86.F2.Prove.F5.HLB.view_of_decodeE hd
  obtain ⟨htag, -, -, h2, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [fld_hdrAt_tag] at htag
  simp only [smallU] at hs
  cases v <;> simp_all [tagOf, Node.units, Node.small, Node.words] <;> (try split at h2) <;> omega

/-- The text's 12-byte test is the model's: on a live expression node the tag byte's test `smallU` is
`Node.small` (application, lambda, pi), by the header view (`ArenaOK2`; regress' open fact U4 for this routine). -/
theorem smallU_of_view {st : Store} {img : StoreImg2} {h : Nat} {v : NodeE} (hok : StoreImgOK2 st img)
    (hv : st.viewE? h = some v) : smallU img.us h = (Node.e v).small := by
  obtain ⟨htag, -, -, -, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [fld_hdrAt_tag] at htag
  have htag' : (img.us.getD h 0#32).toNat % 256 = tagOf (.e v) := htag
  simp only [smallU, htag']
  cases v <;> rfl

theorem post_lift {P P' : Store → StoreImg2 → Prop} {Q Q' : Store → StoreImg2 → SepProp} {F : SepProp}
    (h : ∀ a b, P a b → P' a b ∧ ((Q a b ∗ F) ⊢ Q' a b)) :
    ((∃∗ a, ∃∗ b, ⌜P a b⌝ ∗ Q a b) ∗ F) ⊢ ∃∗ a, ∃∗ b, ⌜P' a b⌝ ∗ Q' a b := by
  rw [SepProp.sepExists_sepConj]
  refine SepProp.sepExists_elim (fun a => ?_)
  rw [SepProp.sepExists_sepConj]
  refine SepProp.sepExists_elim (fun b => ?_)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro a)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro b)
  rw [SepProp.sepConj_assoc]
  refine SepProp.pure_elim (fun hP => ?_)
  obtain ⟨hP', hQ⟩ := h a b hP
  exact SepProp.entails_trans hQ (SepProp.pure_intro hP')

variable [XHost]

def wcorePutC : Contract Args where
  pre x t := (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) ∗
    (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗
      (LCells t.regs.r14.toBitVec x.l ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
    T2MCells t.regs.r14.toBitVec x.m
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.fx.h = x.h ∧ x.h + 2 < x.fx.img.us.length ∧
    x.fx.img.us.length ≤ 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ FreshOK x.fx ∧ XOK x.t ∧ LOK x.l ∧
    SideOK x.m
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜Post x st' img'⌝ ∗
    ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
      (XCells t.regs.r14.toBitVec (tAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec (lAfter x img') ∗
          ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
      T2MCells t.regs.r14.toBitVec (mAfter x img'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64) ∧ WrOK x.t.mbase (8 * x.t.slots.length) ∧
    WrOK x.t.rbase (8 * x.t.recs.length) ∧ WrOK x.l.base (8 * x.l.ws.length) ∧ WrOK x.m.base (8 * x.m.slots.length)

theorem wcorePutC_pre (x : Args) (t : MachineData) :
    wcorePutC.pre x t = (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img
      (t.regs.rsp.toBitVec - 32#64) ∗
      (XCells t.regs.r14.toBitVec x.t ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        (LCells t.regs.r14.toBitVec x.l ∗
          ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
      T2MCells t.regs.r14.toBitVec x.m := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_wcore_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        wcorePutC.args x s ∧ wcorePutC.acc x s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (wcorePutC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return: what the contract's outcome asks, from the image after and the memory. -/
theorem wp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      (((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
        (XCells t.regs.r14.toBitVec (tAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          (LCells t.regs.r14.toBitVec (lAfter x img') ∗
            ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
        T2MCells t.regs.r14.toBitVec (mAfter x img')) ∗ R)) :
    wcorePutC.Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [wcorePutC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  exact SepProp.pure_intro hpost

/-- `wp_ret` with the reservation in the five pieces of the fresh path. -/
theorem wp_ret2 {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    {a b : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ b)) ∗
      (((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
        (XCells t.regs.r14.toBitVec (tAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          (LCells t.regs.r14.toBitVec (lAfter x img') ∗
            ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
        T2MCells t.regs.r14.toBitVec (mAfter x img')) ∗ R)) :
    wcorePutC.Outcome 48 x R ra t ⟨st, ra⟩ :=
  wp_ret hrsp hdf hsaved hkept hpost
    (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (frame48 _ _ _))) hm)

theorem t2m_exit {k : Nat} (hk : XInfixAt code k) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp}
    {ra : Int64} {t s0 : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2} {A : SepProp}
    (hsp : s0.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hdf : s0.df = false) (hkept : Kept t s0)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsi : s0.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v)
    (hS : WrOK s0.regs.r14.toBitVec 4096) (hmok : SideOK x.m) (hT : WrOK x.m.base (8 * x.m.slots.length))
    (hrs : RdOK s0.regs.rsp.toBitVec 8) (he : x.e = false) (hpost : Post x st' img')
    (hn : nres img'.us x.h = false) (hsm : smallU img'.us x.h = true)
    (hA : A ⊢ memRegion (s0.regs.rsp.toBitVec - 48#64) 48)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T2MCells s0.regs.r14.toBitVec x.m ∗ (A ∗
      ((fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 32#64) ∗
        (XCells s0.regs.r14.toBitVec x.t ∗ TowerCell s0.regs.r14.toBitVec x.e ∗ (LCells s0.regs.r14.toBitVec x.l ∗
          ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)))) :
    Runs (Kraken.Labels.label! "kr_wcore_put__t2m") { s0 with dmem := m }
      (C.Tgt (wcorePutC.Outcome 48 x R ra t) n) := by
  refine runs_trans (t2m_runs hk hmok hdi hh hsi hS hT hrs hm) (fun st hst => ?_)
  obtain ⟨hpc, hrsp, hsv, hdf', hk', hm'⟩ := hst
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  rw [hpc]
  refine Runs.done (Or.inl (wp_ret (st' := st') (img' := img') (by rw [hrsp, hsp]) (hdf'.trans hdf)
    ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩ hpost ?_))
  have em : mAfter x img' = sidePut x.m x.h x.v := by simp only [mAfter, he, hn, hsm, Bool.false_eq_true, ↓reduceIte]
  have et : tAfter x img' = x.t := by simp only [tAfter, he, Bool.false_eq_true, ↓reduceIte]
  rw [em, et, lAfter_clear he hn, ← hsp, ← h14, ← h15]
  refine SepProp.Satisfies.mono ?_ hm'
  refine SepProp.entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left hA))
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (wcorePutC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hcap, hsi, hfok, hxok, hlok, hmok⟩,
      ⟨hacc, harea, hM, hR, hLb, hT⟩, hstk, hal⟩ :=
    hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := RdOK.of_wr hBw
  rw [wcorePutC_pre]
  simp only [fCells, StoreCells2, TowerCell]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have hh : x.h < 2 ^ 32 := by omega
  have hj : s.regs.rdi.toBitVec.toNat < x.fx.img.us.length := by omega
  have hb5 : smallU x.fx.img.us x.h = false → s.regs.rdi.toBitVec.toNat + 5 < x.fx.img.us.length := fun hs => by
    rw [hdi]; exact bound5 hfok.1 (by rw [← hhh]; exact hfok.2.1) hs
  xrun hk stops ["kr_wcore_put__t2m"]
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    refine exit_runs (fun m hm => ?_)
    refine hx.use (x := x.xp) (R := T2MCells s.regs.r14.toBitVec x.m ∗ R) (ra := ra) ?_ ?_ ?_ ?_
      (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine Tail.call_of_heap hal hdf (by decide) ?_
      simp only [XPut.xPutC_pre, Args.xp, fCells, StoreCells2, TowerCell, sub32_16]
      rw [he] at hm
      xsep hm
    · refine ⟨hdi, hhh, by show x.h < x.fx.img.us.length; omega, hcap, rfl, ?_, hfok, hxok, hlok, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat % 2 ^ 32 = x.v
        simp only [BitVec.toNat_setWidth]; omega
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 x.v
        refine BitVec.eq_of_toNat_eq ?_
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
    · exact ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hLb⟩
    · exact hstk0
    · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
        (fun a s'' h => ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hkept)
      intro s''
      simp only [XPut.xPutC, wcorePutC, MachineData.noMem]
      rw [← h14, ← h15, ← hsp]
      refine post_lift (fun a b hP => ⟨by simpa only [Post, he, ↓reduceIte] using hP, ?_⟩)
      simp only [Args.xp, tAfter, lAfter, mAfter, he, ↓reduceIte]
      exact SepProp.entails_refl _
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hg : ((x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
    rw [hdi, guard_eq] at hg
    have hn : nres x.fx.img.us x.h = true := by simpa using hg
    have e32 : memRegion (s.regs.rsp.toBitVec - 48#64) 32 = memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗
        (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8) := by
      rw [show (32 : Nat) = 16 + 16 from rfl, memRegion_split _ 16 16 (by decide),
        show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by bv_omega,
        show (16 : Nat) = 8 + 8 from rfl, memRegion_split (s.regs.rsp.toBitVec - 32#64) 8 8 (by decide),
        show s.regs.rsp.toBitVec - 32#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 24#64 by bv_omega]
    rw [e32]
    xcallHe hf with x.fx (frame := F)
    case hd => omega
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfok
      exact ⟨f1, hdi.trans hhh.symm, f2, f3, f4, f5, f6, f7⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hg', h14', h15', hdf', hk'⟩ := hends
      have hk2 : Kept t.noMem s'.noMem :=
        ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf', hk2⟩, hm'⟩))
        | replace hm' := Tail.any_absorb hm')
    case hacc =>
      refine ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, ?_⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
      exact harea
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
    case hret =>
      intro s' _
      simp only [freshC]
      refine Tail.wpS_open2 (fun st1 img1 hφ => ?_)
      obtain ⟨hfs, hok1, hfw, hrax⟩ := hφ
      have hlen1 : img1.us.length = x.fx.img.us.length := hfw.2.1
      have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hB
      have hBw1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hBw
      have hj1 : s.regs.rdi.toBitVec.toNat < img1.us.length := by omega
      have hsm1 : smallU img1.us x.h = smallU x.fx.img.us x.h := freshW_small hfw.2 x.h
      have hb51 : smallU img1.us x.h = false → s.regs.rdi.toBitVec.toNat + 5 < img1.us.length := fun hs => by
        rw [hlen1]; exact hb5 (by rw [← hsm1]; exact hs)
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk stops ["kr_wcore_put__t2m"]
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hovl : x.fx.ovl = 0#64 := by assumption
        xend
        refine wp_ret2 (a := s.regs.rsi.toBitVec) (b := s.regs.rdi.toBitVec) (st' := st1) (img' := img1)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
        · simp only [Post, he, hn]; exact ⟨img1, hfs, hok1, hfw, by simp [hn1]⟩
        · rw [hsp, h14, h15] at hm; simp only [he] at hm
          rw [lAfter_out he hovl, show mAfter x img1 = x.m by simp [mAfter, he, hn1]]
          simp only [fCells, StoreCells2, TowerCell, sub32_16, tAfter, he, Bool.false_eq_true, ↓reduceIte]; xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nres img1.us x.h = false := by
          have := guard_eq img1.us x.h; rw [hg1] at this; simpa using this
        have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (img1.us.getD s.regs.rdi.toBitVec.toNat 0#32))
            - 5#32) = false := by assumption
        rw [tag_ult, hdi] at ht
        have hs1 : smallU img1.us x.h = true := by simpa using ht
        refine exit_runs (fun m hm => ?_)
        refine t2m_exit hk (st' := st1) (img' := img1)
          (A := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
          hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hh hsi hSw hmok hT hrs he ?_ hn1 hs1 (frame48 _ _ _) ?_
        · simp only [Post, he, hn]; exact ⟨img1, hfs, hok1, hfw, by simp [hn1, wImg, hs1]⟩
        · simp only [fCells, StoreCells2, TowerCell, sub32_16]
          rw [he] at hm ⊢
          xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nres img1.us x.h = false := by
          have := guard_eq img1.us x.h; rw [hg1] at this; simpa using this
        have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (img1.us.getD s.regs.rdi.toBitVec.toNat 0#32))
            - 5#32) = true := by assumption
        rw [tag_ult, hdi] at ht
        have hs1 : smallU img1.us x.h = false := by simpa using ht
        have hb := hb51 hs1
        xrun hk
        xend
        refine wp_ret2 (a := s.regs.rsi.toBitVec) (b := s.regs.rdi.toBitVec) (st' := st1)
          (img' := { img1 with us := putT2 img1.us x.h x.v })
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
        · simp only [Post, he, hn]; exact ⟨img1, hfs, hok1, hfw, by simp [hn1, wImg, hs1]⟩
        · rw [hsp, h14, h15, hdi, low32_of hsi] at hm; simp only [he] at hm
          rw [lAfter_clear he (by show nres (putT2 img1.us x.h x.v) x.h = false; rw [nres_putT2_self]; exact hn1),
            show mAfter x { img1 with us := putT2 img1.us x.h x.v } = x.m by
              simp [mAfter, he, nres_putT2_self, hn1, smallU_putT2_self, hs1]]
          simp only [fCells, StoreCells2, TowerCell, sub32_16, putT2, tAfter, he, Bool.false_eq_true, ↓reduceIte]
          xsep hm
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hovl : x.fx.ovl ≠ 0#64 := by
          have h0 : (x.fx.ovl == 0#64) = false := by assumption
          simpa using h0
        have hq : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 x.v := by
          refine BitVec.eq_of_toNat_eq ?_
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        refine exit_runs (fun m hm => ?_)
        refine hl.use (x := ⟨x.l, x.h, 7⟩)
          (R := ((fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx img1 (s.regs.rsp.toBitVec - 32#64) ∗
            (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e)) ∗
            T2MCells s.regs.r14.toBitVec x.m) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
          (fun st hst => Eventually.done _ (Or.inl ?_))
        · refine Tail.call_of_heap hal rfl (by decide) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (frame48 _ s.regs.rsi.toBitVec s.regs.rdi.toBitVec))) ?_
          simp only [LmPut.lmPutC_pre, MachineData.noMem, fCells, StoreCells2, TowerCell, sub32_16]
          xsep hm
        · refine ⟨hlok, ?_, ?_, show (7 : Nat) < 8 by omega⟩
          · exact (show s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h by
              rw [hdi]; exact Nat.mod_eq_of_lt (by omega))
          · exact (show (7#64 : BitVec 64).toNat % 2 ^ 32 = 7 by decide)
        · exact ⟨hS, hLb⟩
        · exact hstk0
        · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
            (fun _ _ h => h.elim)
          intro s''
          simp only [LmPut.lmPutC, wcorePutC, MachineData.noMem]
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
          rw [show tAfter x img1 = x.t by simp only [tAfter, he, Bool.false_eq_true, ↓reduceIte],
            show mAfter x img1 = x.m by simp [mAfter, he, hn1],
            lAfter_lm he hn1 hovl, ← hq, ← h14, ← h15, ← hsp]
          refine SepProp.entails_trans (X86WP.Heap.Entails.of_eq (by ac_rfl)) (SepProp.pure_intro ?_)
          simp only [Post, he, hn, Bool.false_eq_true, ↓reduceIte]
          exact ⟨img1, hfs, hok1, hfw, by simp [hn1]⟩
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.fx.img.us x.h = false := by
      have := guard_eq x.fx.img.us x.h; rw [hg] at this; simpa using this
    have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32))
        - 5#32) = false := by assumption
    rw [tag_ult, hdi] at ht
    have hs : smallU x.fx.img.us x.h = true := by simpa using ht
    refine exit_runs (fun m hm => ?_)
    refine t2m_exit hk (st' := x.fx.st) (img' := x.fx.img) (A := memRegion (s.regs.rsp.toBitVec - 48#64) 48)
      hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hdi hh hsi hSw hmok hT hrs he ?_ hn hs (SepProp.entails_refl _) ?_
    · simp [Post, he, hn, wImg, hs]
    · simp only [fCells, StoreCells2, TowerCell, sub32_16]
      rw [he] at hm ⊢
      xsep hm
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.fx.img.us x.h = false := by
      have := guard_eq x.fx.img.us x.h; rw [hg] at this; simpa using this
    have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32))
        - 5#32) = true := by assumption
    rw [tag_ult, hdi] at ht
    have hs : smallU x.fx.img.us x.h = false := by simpa using ht
    have hb := hb5 hs
    xrun hk
    xend
    refine wp_ret (st' := x.fx.st) (img' := { x.fx.img with us := putT2 x.fx.img.us x.h x.v })
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · simp [Post, he, hn, wImg, hs]
    · rw [hsp, h14, h15, hdi, low32_of hsi] at hm; simp only [he] at hm
      rw [lAfter_clear he (by show nres (putT2 x.fx.img.us x.h x.v) x.h = false; rw [nres_putT2_self]; exact hn),
        show mAfter x { x.fx.img with us := putT2 x.fx.img.us x.h x.v } = x.m by
          simp [mAfter, he, nres_putT2_self, hn, smallU_putT2_self, hs]]
      simp only [fCells, StoreCells2, TowerCell, sub32_16, putT2, tAfter, he, Bool.false_eq_true, ↓reduceIte]
      xsep hm

theorem wcorePut_meets_code {k : Nat} (hk : XInfixAt code k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    wcorePutC.Meets 48 (Kraken.Labels.label! "kr_wcore_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hf hx hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

theorem kr_wcore_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.kr_wcore_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    wcorePutC.Meets 48 (Kraken.Labels.label! "kr_wcore_put") :=
  wcorePut_meets_code (code_eq_text ▸ hk) hf hx hl

end ConLecheX86.F2.Prove.Kept.WcorePut
