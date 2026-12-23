import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.Store.GenLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P5.Grt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

open ConLecheX86.F2.Prove.F11.G4.P5.CodeGrt
open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

/-- The ghost at the copy loops: the model state after `st_mk_fvar`, the image, the fuel word, the room's top after
`ib_alloc`; the class's TMAJ and its words; the index fvars (list address, handles) and the rest of `ib_gen_major`'s
records; the major and its fvar; the buffer; the loop's counter. -/
structure CG where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  M : TargetMajor
  tm : List (BitVec 64)
  L : BitVec 64
  ifs : List Handle
  J : SepProp
  maj : Handle
  tf : Handle
  bs : BitVec 64
  j : Nat

inductive Cut (T : TierI) | entry | cp1 (g : CG T) | cp2 (g : CG T) | tail (g : CG T)

abbrev u32h (hs : List Handle) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

/-- The buffer's bytes: `4 (|pre| + |ifs| + 1)` rounded up to 8. -/
def nbuf (a : IArgs T GrtA) (g : CG T) : Nat := round8 (4 * (a.a.g.pre.length + g.ifs.length + 1))

/-- The facts of both loop heads (registers and ghost) besides the counter's registers. -/
def CpRegs (nd : Nat) (a : IArgs T GrtA) (t s : MachineData) (g : CG T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.G ∧ s.regs.rbp.toBitVec = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) ∧
    s.regs.r12.toBitVec.toNat = a.a.c ∧ s.regs.r13.toBitVec = g.L ∧ s.regs.rax.toBitVec = g.bs ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (grtC T nd).args a s0 ∧ (grtC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    (∃ σ1 σ2 : RState, (@targetMajorAtF2 RState T.I a.a.g.cls a.a.c) a.σ = .ok (g.M, σ1) ∧
      (@ConLecheX86.F2.Prove.F11.G4.P2.majorAfter RState T.I a.a.g g.M a.a.c a.a.g.pre.length) σ1 = .ok (some (g.ifs, g.maj), σ2) ∧
      (@internEF2 RState T.I (.fvar (a.a.g.pre.length + g.ifs.length) g.maj)) σ2 = .ok (g.tf, g.σ)) ∧
    a.a.g.cls[a.a.c]? = some g.M ∧ TmOK g.M g.tm ∧ g.ifs.length = g.M.nIdx ∧
    ((X86WP.Heap.pointsToWords32 g.L (P1.u32l g.ifs) ∗ g.J) ⊢ memRegion a.rt (g.bs.toNat - a.rt.toNat)) ∧
    GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ RdOK (gPre a.a.q.gw) (4 * a.a.g.pre.length) ∧
    RdOK (gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)) 64 ∧ RdOK g.L (4 * g.ifs.length) ∧
    WrOK g.bs (nbuf T a g) ∧
    a.rt.toNat ≤ g.bs.toNat ∧ g.rt.toNat = g.bs.toNat + nbuf T a g ∧
    LiveE g.σ.store g.maj ∧ LiveE g.σ.store g.tf ∧ (∀ h ∈ g.ifs, LiveE g.σ.store h) ∧ P2.GLive g.σ.store a.a.g ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    IbRoomOK a.rb g.rt a.rl

def cpMem (a : IArgs T GrtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : CG T) (w : List (BitVec 32))
    (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.bs) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₃₂ BitVec.ofNat 32 g.tf) ∗ memRegion (s.regs.rsp.toBitVec + 12#64) 4 ∗
    (s.regs.rsp.toBitVec ↦₃₂ BitVec.ofNat 32 g.maj) ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    GRO a.a.G a.a.g a.a.q ∗ ((gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)) ↦₆₄ᵣ* g.tm) ∗
    (a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗ (gPre a.a.q.gw ↦₃₂ᵣ* P1.u32l a.a.g.pre) ∗
    X86WP.Heap.pointsToWords32 g.L (P1.u32l g.ifs) ∗ g.J ∗
    X86WP.Heap.pointsToWords32 g.bs w ∗ memRegion (g.bs + BitVec.ofNat 64 (4 * w.length)) (nbuf T a g - 4 * w.length) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The reduction state's cells besides the arena (F7 Whnf's `KRest`, here without importing that file). -/
def KRest' (S B : BitVec 64) (x : KImg T.V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    T.V.T.cells S x.tv ∗ T.V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ T.V.keptCells S B x.kept

theorem kcells_eq (S B : BitVec 64) (x : KImg T.V) :
    KCells T.V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRest' T S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRest', sepConj_assoc]

omit [XHost] in
/-- An owned u32 list around cell `j` at a 64-bit index register (the effective address of `(%a,%j,4)`). -/
theorem words32_splitB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    X86WP.Heap.pointsToWords32 a vs = ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
      (X86WP.Heap.pointsToWords32 a (vs.take j.toNat) ∗
        X86WP.Heap.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  rw [X86WP.Heap.WordList.words32_cell a vs j.toNat hj, ← X86WP.Heap.WordList.ix4_addr0]

omit [XHost] in
/-- Unit `h + 3` of a live `fvar` node `h` (the u32 at byte 12): its type. -/
theorem fvar_ty_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) :
    img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 ty := by
  have hf : u64At img.us (h + 2) = pack i ty := viewE_fields hok.arena hv
  have hfb : FixBounds (.e (.fvar i ty)) :=
    fixBounds_of_live hok.wf (ConLecheX86.Link.node?_of_viewE hv) rfl
  simp only [FixBounds] at hfb
  exact (u64At_pack hf hfb.1 hfb.2).2

omit [XHost] in
theorem binders_run {σ : Type} [IndCtx σ] (s : σ) :
    ∀ (ifs : List Handle), (∀ h ∈ ifs, LiveE (IndCtx.store s) h) →
      (ifs.mapM classBinder : AM σ (List Handle)) s = .ok (ifs.map (Dread.fvarTyP (IndCtx.store s)), s)
  | [], _ => rfl
  | h :: hs, hl => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.1 (hl h (List.mem_cons_self ..))
    have ih := binders_run s hs (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have h1 := Dread.fvarTypeD_run (σ := σ) (s := s) hv
    simp only [List.mapM_cons, classBinder, List.map_cons]
    show ((fvarTypeD h).run s >>= fun (p : Handle × σ) => _) = _
    rw [h1]
    simp only [bind, Except.bind, StateT.bind, ih]; rfl

omit [XHost] in
/-- The tag byte of a live expression node, zero-extended to 32 bits. -/
theorem tag32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have ht := viewE_tag hok.arena hv
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by
    cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h0 : (img.us.getD h 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e e) := ht
  omega

omit [XHost] in
/-- Not an fvar (tag byte not 2): the binder is the handle itself. -/
theorem binder_nf {st : Store} {h : Nat} {e : NodeE} (hv : st.viewE? h = some e)
    (ht : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) == 2#32) = false) :
    Dread.fvarTyP st h = h := by
  cases e with
  | fvar i ty => simp [ConLecheX86.Prove.Store.tagOf] at ht
  | _ => simp [Dread.fvarTyP, hv]

omit [XHost] in
/-- An fvar (tag byte 2): the u32 at byte 12 is the binder. -/
theorem binder_fv {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 2#32) :
    img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 (Dread.fvarTyP st h) := by
  cases e with
  | fvar i ty => rw [fvar_ty_word hok hv]; simp [Dread.fvarTyP, hv]
  | _ => simp [ConLecheX86.Prove.Store.tagOf] at ht

/-! ## Lending an owned record read-only to a callee (what the tail's `mk_app_n` and `ib_close_tele` need) -/

/-- An owned u32 list lends its read-only image. -/
theorem lends_words32 : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
    Lends (X86WP.Heap.pointsToWords32 a vs) (a ↦₃₂ᵣ* vs)
  | _, [] => Lends.emp
  | a, v :: vs => by
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact (Lends.pointsTo32 a v).sepConj (lends_words32 _ vs)

/-- **An owned handle list lends `HsRO`** (its facts given). -/
theorem lends_hsRO (L : BitVec 64) (hs : List Handle) (hlt : ∀ x ∈ hs, x < 2 ^ 32)
    (hrd : RdOK L (4 * hs.length)) :
    Lends (X86WP.Heap.pointsToWords32 L (P1.u32l hs)) (HsRO L hs) := by
  rw [P1.hsRO_eq, pure_sepConj_of_true ⟨hlt, hrd⟩]
  exact lends_words32 _ _

def cuts (nd : Nat) (a : IArgs T GrtA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_class_gen_rec_ty" | .cp1 _ => "ib_class_gen_rec_ty__cp1"
      | .cp2 _ => "ib_class_gen_rec_ty__cp2" | .tail _ => "ib_class_gen_rec_ty__cp2d"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (grtC T nd).args a s ∧ (grtC T nd).acc a s
    | .cp1 g => fun s => CpRegs T nd a t s g ∧ s.regs.r8.toBitVec = gPre a.a.q.gw ∧
        s.regs.rcx.toBitVec.toNat = g.j ∧ g.j ≤ a.a.g.pre.length
    | .cp2 g => fun s => CpRegs T nd a t s g ∧
        s.regs.r8.toBitVec = g.bs + BitVec.ofNat 64 (4 * a.a.g.pre.length) ∧
        s.regs.rcx.toBitVec.toNat = g.j ∧ g.j ≤ g.ifs.length
    | .tail g => fun s => CpRegs T nd a t s g ∧
        s.regs.r8.toBitVec = g.bs + BitVec.ofNat 64 (4 * a.a.g.pre.length) ∧
        s.regs.rcx.toBitVec.toNat = g.ifs.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((grtC T nd).pre a t.noMem ∗ R))
    | .cp1 g => fun s => SepProp.Satisfies (cpMem T a R ra t g (u32h (a.a.g.pre.take g.j)) s)
    | .cp2 g => fun s => SepProp.Satisfies (cpMem T a R ra t g
        (u32h (a.a.g.pre ++ (g.ifs.take g.j).map (Dread.fvarTyP g.σ.store))) s)
    | .tail g => fun s => SepProp.Satisfies (cpMem T a R ra t g
        (u32h (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store))) s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .cp1 g => fun _ => a.a.g.pre.length - g.j + g.ifs.length + 2
    | .cp2 g => fun _ => g.ifs.length - g.j + 1
    | .tail _ => fun _ => 0

theorem r_cp1 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T GrtA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : CG T) :
    (cuts T nd a R ra t).Region ((grtC T nd).Outcome 0 a R ra t) (.cp1 g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
    hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
    hroom⟩, hr8, hrcx, hj⟩ := hpre
  have hgl8 : 6 < a.a.q.gw.length := by rw [hgok.len]; decide
  simp only [cpMem]
  have hrg' : RdOK s.regs.rbx.toBitVec (8 * a.a.q.gw.length) := by rw [hrbx, hgok.len]; exact hrg
  have hrp' : RdOK s.regs.r8.toBitVec (4 * (P1.u32l a.a.g.pre).length) := by
    rw [hr8, List.length_map]; exact hrp
  have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat =
      a.a.g.pre.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hgok.npre
  have hwl : (u32h (List.take g.j a.a.g.pre)).length = g.j := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hj]
  have hnb : 4 * (a.a.g.pre.length + g.ifs.length + 1) ≤ nbuf T a g := by unfold nbuf round8; omega
  rw [← hrbx, ← hr8, hwl]
  xrun hk
  case h.h.hf =>
    rename_i hne
    have hjl : g.j < a.a.g.pre.length := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.lt_or_ge g.j a.a.g.pre.length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrcx, hnp]; omega)) this
    have hidx : s.regs.rcx.toBitVec.toNat < (P1.u32l a.a.g.pre).length := by rw [List.length_map]; omega
    have hb := g.bs.isLt
    have hsplit : memRegion (g.bs + BitVec.ofNat 64 (4 * g.j)) (nbuf T a g - 4 * g.j) =
        memRegion (s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 ∗
          memRegion (g.bs + BitVec.ofNat 64 (4 * (g.j + 1))) (nbuf T a g - 4 * (g.j + 1)) := by
      rw [show nbuf T a g - 4 * g.j = 4 + (nbuf T a g - 4 * (g.j + 1)) by omega, memRegion_split _ _ _ (by
        have := hroom.le2; have := a.rl.isLt; omega)]
      congr 2
      · rw [hrax]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]; omega
      · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have hea : s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64 = g.bs + BitVec.ofNat 64 (4 * g.j) := by
      rw [hrax]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]; omega
    have hwj : WrOK (s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [hea]; exact hwb.sub _ _ (by omega)
    rw [hsplit, ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.rcx.toBitVec _ hidx]
    xrun hk
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = g.j + 1 := by
      rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.cp1 { g with j := g.j + 1 })
    · exact ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
        hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
        hroom⟩, hr8, hj1, by omega⟩
    · rw [← ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.rcx.toBitVec _ hidx, hrbx, hr8, hea] at hm
      have htk : u32h (List.take (g.j + 1) a.a.g.pre) =
          u32h (List.take g.j a.a.g.pre) ++ [(P1.u32l a.a.g.pre).getD s.regs.rcx.toBitVec.toNat 0#32] := by
        have hv : (P1.u32l a.a.g.pre).getD g.j 0#32 = BitVec.ofNat 32 a.a.g.pre[g.j] := by
          simp [P1.u32l, List.getD_eq_getElem?_getD, hjl]
        rw [hrcx, hv]
        simp only [u32h, List.take_add_one, List.getElem?_eq_getElem hjl, List.map_append, Option.toList_some,
          List.map_cons, List.map_nil]
      simp only [cpMem]
      rw [htk, X86WP.Heap.WordList.words32_append, List.length_append, hwl]
      simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp, List.length_singleton]
      simp only [nbuf] at hm ⊢
      xsep hm
    · show a.a.g.pre.length - (g.j + 1) + g.ifs.length + 2 < a.a.g.pre.length - g.j + g.ifs.length + 2; omega
  case ht.h.h =>
    rename_i heq _
    have hjn : g.j = a.a.g.pre.length := by rw [← hrcx, heq, hnp]
    xcut (.cp2 { g with j := 0 })
    · refine ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
        hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
        hroom⟩, ?_, by first | rfl | trivial, Nat.zero_le _⟩
      show s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64 = g.bs + BitVec.ofNat 64 (4 * a.a.g.pre.length)
      rw [hrax]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]; omega
    · rw [hrbx, hr8, hjn, List.take_length] at hm
      simp only [cpMem, nbuf, List.take_zero, List.map_nil, List.append_nil] at hm ⊢
      rw [List.length_map]
      xsep hm
    · show g.ifs.length - 0 + 1 < a.a.g.pre.length - g.j + g.ifs.length + 2; omega

set_option maxHeartbeats 1000000 in
theorem r_cp2 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T GrtA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : CG T) :
    (cuts T nd a R ra t).Region ((grtC T nd).Outcome 0 a R ra t) (.cp2 g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
    hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
    hroom⟩, hr8, hrcx, hj⟩ := hpre
  have hwl : (u32h (a.a.g.pre ++ (g.ifs.take g.j).map (Dread.fvarTyP g.σ.store))).length =
      a.a.g.pre.length + g.j := by
    simp only [List.length_map, List.length_append, List.length_take, Nat.min_eq_left hj]
  have hnb : 4 * (a.a.g.pre.length + g.ifs.length + 1) ≤ nbuf T a g := by unfold nbuf round8; omega
  have htl : g.tm.length = 8 := htm.len
  have hrm' : RdOK s.regs.rbp.toBitVec (8 * g.tm.length) := by rw [hrbp, htl]; exact hrm
  have hrl' : RdOK s.regs.r13.toBitVec (4 * (P1.u32l g.ifs).length) := by rw [h13, List.length_map]; exact hrl
  have hni : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tm.getD 1 0#64 >>> 32))).toNat = g.ifs.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnidx]
    exact htm.nidx
  simp only [cpMem]
  rw [hwl, ← hrbp, ← h13]
  xrun hk
  case ht =>
    rename_i heq
    have hjn : g.j = g.ifs.length := by rw [← hrcx, heq, hni]
    xcut (.tail g)
    · exact ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
        hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
        hroom⟩, hr8, by rw [hrcx, hjn]⟩
    · rw [hrbp, h13, hjn, List.take_length] at hm
      simp only [cpMem, List.length_map, List.length_append]
      xsep hm
    · show 0 < g.ifs.length - g.j + 1; omega
  case h.hf =>
    rename_i hne
    have hjl : g.j < g.ifs.length := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.lt_or_ge g.j g.ifs.length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrcx, hni]; omega)) this
    have hidx : s.regs.rcx.toBitVec.toNat < (P1.u32l g.ifs).length := by rw [List.length_map]; omega
    obtain ⟨hh, hhe⟩ : ∃ hh : Nat, (g.ifs[g.j] : Nat) = hh := ⟨_, rfl⟩
    have hlv : LiveE g.σ.store hh := hhe ▸ hli _ (List.getElem_mem hjl)
    obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlv
    have hok := hrep.1
    have hsp3 : hh + 3 ≤ g.x.img.us.length := ConLecheX86.F2.Prove.F7.viewE_span hok hv
    have hvj : (P1.u32l g.ifs).getD s.regs.rcx.toBitVec.toNat 0#32 = BitVec.ofNat 32 hh := by
      rw [← hhe]; simp [P1.u32l, List.getD_eq_getElem?_getD, hrcx, hjl]
    have hwsl : g.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf.cap_le
    have hl32 : hh < 2 ^ 32 := by omega
    have hidxA : (BitVec.setWidth 64 ((P1.u32l g.ifs).getD s.regs.rcx.toBitVec.toNat 0#32)).toNat = hh := by
      rw [hvj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32, Nat.mod_eq_of_lt (by omega)]
    have hrB : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
    have hrA : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hrB]; exact RdOK.of_wr hka.1.2.1
    have hb := g.bs.isLt
    have hea : s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64 =
        g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.j)) := by
      rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]; omega
    have hwj : WrOK (s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [hea]; exact hwb.sub _ _ (by omega)
    have hsplit : memRegion (g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.j)))
          (nbuf T a g - 4 * (a.a.g.pre.length + g.j)) =
        memRegion (s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 ∗
          memRegion (g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.j + 1)))
            (nbuf T a g - 4 * (a.a.g.pre.length + g.j + 1)) := by
      rw [show nbuf T a g - 4 * (a.a.g.pre.length + g.j) = 4 + (nbuf T a g - 4 * (a.a.g.pre.length + g.j + 1)) by
        omega, memRegion_split _ _ _ (by have := hroom.le2; have := a.rl.isLt; omega), hea]
      congr 2
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [words32_splitB _ s.regs.rcx.toBitVec _ hidx, hsplit]
    rw [kcells_eq, show X86WP.Heap.pointsToWords32 a.B g.x.img.us =
      X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us by rw [hrB]]
    have hsplitT : (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
          (BitVec.setWidth 64 ((P1.u32l g.ifs).getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) = 2#32 ∧
        (BitVec.setWidth 64 ((P1.u32l g.ifs).getD s.regs.rcx.toBitVec.toNat 0#32)).toNat + 4 ≤
          g.x.img.us.length) ∨
      BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
          (BitVec.setWidth 64 ((P1.u32l g.ifs).getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) ≠ 2#32 := by
      rw [hidxA, tag32 hok hv]
      by_cases hb : ∃ i ty, e = .fvar i ty
      · obtain ⟨i, ty, rfl⟩ := hb
        left
        refine ⟨rfl, ?_⟩
        have := (ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv).2
        simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
        simp only [Handle] at this ⊢
        omega
      · right
        intro he
        cases e with
        | fvar i ty => exact hb ⟨i, ty, rfl⟩
        | _ => simp [ConLecheX86.Prove.Store.tagOf] at he
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = g.j + 1 := by
      rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
    rcases hsplitT with ⟨hX, hU4⟩ | hX
    ·
      have htag : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 2#32 := by
        rw [hidxA, tag32 hok hv] at hX; exact hX
      have hfv := binder_fv hok hv htag
      xrun hk
      xcut (.cp2 { g with j := g.j + 1 })
      · exact ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
          hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
          hroom⟩, hr8, hj1, by omega⟩
      · rw [← words32_splitB _ s.regs.rcx.toBitVec _ hidx, hrB, ← kcells_eq, hrbp, h13, hea, hidxA] at hm
        simp only [hfv] at hm
        have htk : u32h (a.a.g.pre ++ (g.ifs.take (g.j + 1)).map (Dread.fvarTyP g.σ.store)) =
            u32h (a.a.g.pre ++ (g.ifs.take g.j).map (Dread.fvarTyP g.σ.store)) ++
              [BitVec.ofNat 32 (Dread.fvarTyP g.σ.store hh)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjl]
          simp only [u32h, List.map_append, List.append_assoc, Option.toList_some, List.map_cons, List.map_nil, hhe]
        simp only [cpMem]
        rw [htk, X86WP.Heap.WordList.words32_append, List.length_append, hwl]
        simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp,
          List.length_singleton]
        simp only [nbuf] at hm ⊢
        xsep hm
      · show g.ifs.length - (g.j + 1) + 1 < g.ifs.length - g.j + 1; omega
    ·
      have htag : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) == 2#32) = false := by
        rw [hidxA, tag32 hok hv] at hX; exact beq_eq_false_iff_ne.2 hX
      have hbn := binder_nf hv htag
      have hX' : (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
          (BitVec.setWidth 64 ((P1.u32l g.ifs).getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) == 2#32) = false :=
        beq_eq_false_iff_ne.2 hX
      xstep 4
      all_goals try (first
        | (exfalso; apply hX; assumption)
        | (exfalso; apply hX; exact Eq.symm ‹_›)
        | (exfalso; apply hX; bv_omega))
      xrun hk
      xcut (.cp2 { g with j := g.j + 1 })
      · exact ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
          hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
          hroom⟩, hr8, hj1, by omega⟩
      · rw [← words32_splitB _ s.regs.rcx.toBitVec _ hidx, hrB, ← kcells_eq, hrbp, h13, hea, hvj] at hm
        have htk : u32h (a.a.g.pre ++ (g.ifs.take (g.j + 1)).map (Dread.fvarTyP g.σ.store)) =
            u32h (a.a.g.pre ++ (g.ifs.take g.j).map (Dread.fvarTyP g.σ.store)) ++ [BitVec.ofNat 32 hh] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjl]
          simp only [u32h, List.map_append, List.append_assoc, Option.toList_some, List.map_cons, List.map_nil, hhe,
            hbn]
        simp only [cpMem]
        rw [htk, X86WP.Heap.WordList.words32_append, List.length_append, hwl]
        simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp,
          List.length_singleton]
        simp only [nbuf] at hm ⊢
        xsep hm
      · show g.ifs.length - (g.j + 1) + 1 < g.ifs.length - g.j + 1; omega

/-- A give-up's frame: what `X` the callee kept is any heap (F7 Whnf's `end_any`). -/
theorem end_any5 {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.F2.Prove.F11.G4.P5.Grt
