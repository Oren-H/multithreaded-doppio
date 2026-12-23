import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleModel
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KView KImg KCells KRep KGeom KAcc KArgs KAt rmC whnfC wpS_callK Geom viewE_span
  viewE_sort zero_decodes
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode (code)

namespace ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf

/-! ## Small lemmas -/

theorem wt_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A pure fact of the memory, taken out. -/
theorem wt_pure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {A P : SepProp} (he : A ⊢ ⌜φ⌝ ∗ P) (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies A) := by
  intro m hm
  obtain ⟨hh, h1, h2⟩ := SepProp.Satisfies.mono he hm
  rw [pure_sepConj] at h1
  exact h h1.1 m ⟨hh, h1.2, h2⟩

theorem wt_pure3 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {A B C F : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  wt_pure (by rw [sepConj_assoc ⌜φ⌝, sepConj_pure_left_comm, sepConj_pure_left_comm]; exact entails_refl _) h

/-- A live expression node is not handle 0 and lies below `2^32`, inside the arena. -/
theorem wt_live {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; exact words_e_ge e
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem wt_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  have ht' : (us.getD h 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e e) := viewE_tag har hv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A bound in `Nat` (a `Handle`-typed one is invisible to `omega`). -/
theorem lt32_of_le {a b : Nat} (h : a + 3 ≤ b) (hb : b < 2 ^ 32) : a < 2 ^ 32 := by omega

/-- A bound in `Nat`. -/
theorem lt32 {a : Nat} (h : a < 2 ^ 32) : a < 2 ^ 32 := h

theorem wt_end {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The store's and the view's cells besides the arena. -/
def KRestW (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem KCells_arena (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestW V S B x := by
  simp only [KCells, StoreCells2, KRestW, sepConj_assoc]

theorem wt_zext32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]
  omega

/-- The stack area split below the frame of 40 bytes. -/
theorem area_split40' {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 40) 40 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 40) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The level of a sort node: a live level node below `2^32`. -/
theorem wt_sortL {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    LiveL st u ∧ u < 2 ^ 32 := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hl : (st.decodeL u).isSome := by simpa using hd
  have hvl : (st.viewL? u).isSome := by
    rw [Store.decodeL.eq_def] at hl
    cases hc : st.viewL? u with
    | none => rw [hc] at hl; simp at hl
    | some _ => rfl
  refine ⟨hvl, ?_⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hvl
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewL hw)).2

theorem wt_frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- **The memory at the return** (the loop's `b = rsp - 40`): the return cell, the four saved words and the copy
of `rdx` given back to the stack area; the post's parts `A B C`; the caller's frame. -/
theorem wt_ret_mem {m : DataMem} {b lo ra v1 v2 v3 v4 v5 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5) ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  rw [wt_frame5 h40]
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  rw [e1, e2, e3, e4, e5]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) ?_
  xent

/-- `tcallK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "tcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| tcallK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cut table -/

variable (T : TierI) [XHost]

inductive Cut (V : KView) where
  | entry
  | loop (m : Nat) (σm : RState) (xm : KImg V) (φm : Nat) (em : Handle) (out : List Handle)

/-- The frame, relative to the loop's stack pointer `b` (the entry's `rsp - 40`): the return cell, the four saved
registers, the copy `ri` of `rdx` (the first fvar index `i`) at `0(%rsp)`. -/
def FrameW (ra : Int64) (t : MachineData) (b ri : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ ri)

def RoomL (x : WtA) (out : List Handle) : SepProp :=
  IbRoom x.S x.rb (wtTop x) x.rl ∗ (IbList x.rt (u32s out) ∗
    memRegion (x.rt + BitVec.ofNat 64 (4 * out.length)) (round8 (4 * x.n) - 4 * out.length))

/-- What holds at the loop head besides the memory. -/
def LoopPre (nd : Nat) (y : KArgs T.V WtA) (t : MachineData) (m : Nat) (σm : RState) (xm : KImg T.V) (φm : Nat)
    (em : Handle) (out : List Handle) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ y.a.S = y.S ∧ y.e = false ∧
  s.regs.rbx.toBitVec.toNat = em ∧ s.regs.rbp.toBitVec.toNat = y.a.n - m ∧
  s.regs.r12.toBitVec.toNat = y.a.i + m ∧ s.regs.r13.toBitVec = y.a.rt ∧
  m ≤ y.a.n ∧ out.length = m ∧ y.a.i + y.a.n < 2 ^ 62 ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ y.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ fuelTop ∧
  @whnfTelescopeF2 RState T.I y.a.mode y.fe y.a.i y.a.n y.a.e [] y.σ =
    @whnfTelescopeF2 RState T.I y.a.mode y.fe (y.a.i + m) (y.a.n - m) em out σm ∧
  KRep T.V y.fe xm σm ∧ KGeom T.V y.x xm ∧ y.σ.store.Ext σm.store ∧ φm ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σm.store y.x.img xm.img ∧
  LiveE σm.store em ∧ (∀ d ∈ out, LiveE σm.store d) ∧ KAcc T.V y.S y.B xm ∧
  IbRoomOK y.a.rb y.a.rt y.a.rl ∧ y.a.rt.toNat + round8 (4 * y.a.n) ≤ y.a.rl.toNat ∧
  IbRoomAcc y.a.S y.a.rt y.a.rl

def cuts (nd : Nat) (y : KArgs T.V WtA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab | .entry => "ib_whnf_tele" | .loop .. => "ib_whnf_tele__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfTeleK T nd).args y s ∧ (whnfTeleK T nd).acc y s
    | .loop m σm xm φm em out => LoopPre T nd y t m σm xm φm em out
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((whnfTeleK T nd).pre y t.noMem ∗ R))
    | .loop _ _ xm φm _ out => fun _ => SepProp.Satisfies (FrameW ra t (t.regs.rsp.toBitVec - 40#64) (BitVec.ofNat 64 y.a.i) ∗
        ((KCells T.V y.S y.B xm ∗ KnotWords y.S y.lim φm y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ (RoomL y.a out ∗ R)))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop m .. => fun _ => y.a.n - m

theorem tele_out_ret (nd : Nat) {y : KArgs T.V WtA} {F : SepProp} {ra : Int64} {t st : MachineData}
    (vs : List Handle) (u : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : @whnfTelescopeF2 RState T.I y.a.mode y.fe y.a.i y.a.n y.a.e [] y.σ = .ok ((vs, u), σ') ∧
      resTele (vs, u) σ' st.noMem ∧ KRep T.V y.fe x' σ' ∧ KGeom T.V y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img)
    (hlen : vs.length = y.a.n) (hrdx : st.regs.rdx.toBitVec = y.a.rt)
    (hround : y.a.rt.toNat + round8 (4 * y.a.n) ≤ y.a.rl.toNat)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ RoomL y.a vs ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ F)) :
    (whnfTeleK T nd).Outcome 0 y F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  refine Entails.sepExists_right (vs, u) (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' ?_)))
  refine SepProp.entails_trans ?_ (SepProp.pure_intro hres)
  simp only [whnfTeleSig, RoomL]
  refine SepProp.entails_trans ?_ (sepConj_mono_right (SepProp.pure_intro ?_))
  · rw [hlen]; xent
  · exact ⟨hlen, hrdx, hround⟩

/-! ## The entry -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 48 ≤ nd)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (y : KArgs T.V WtA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd y R ra t).Region ((whnfTeleK T nd).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hlive, hin, hS, hroom⟩, hrep, hn, htop, hlo,
    hneed⟩, he⟩, ⟨⟨hacc, -, harea⟩, hracc⟩⟩ := hpre
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hneed' : y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hlo40 : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by omega)
  refine wt_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    memRegion y.lo ((s.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
    (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ IbRoom y.a.S y.a.rb y.a.rt y.a.rl) ∗ R) ?_ ?_
  · simp only [whnfTeleK, xa, rmCO, rmC, whnfTeleSig, hr]
    rw [area_split40' hlo40]
    xent
  xrun hk
  have hl48 : y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
    rw [show (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    omega
  xcallHe halloc with (⟨y.a.rb, y.a.rt, y.a.rl⟩ : AllocArgs) (frame := F0)
  case hd => omega
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.ofNat_eq_ofNat,
      BitVec.sub_zero, memRegion_zero, emp_sepConj]
    rw [hS, memRegion_split_below (n := 8) hl48]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc s.regs.r14.toBitVec y.a.rt y.a.rl; rw [hS]; exact hracc
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
    have := harea.below (n := 48) (by omega)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8 by bv_omega] at this
    exact this.guard (slack := 0) (by have := this.1; omega)
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
      hkept, wt_end hm' (by xent)⟩))
  case hret =>
    intro s1 hres1
    simp only [ibAllocC]
    refine wt_pure3 (fun hφ => ?_)
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hφ hres1
    have h4n : (s.regs.rsi.toBitVec <<< 2).toNat = 4 * y.a.n := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsi]; omega
    have hround : y.a.rt.toNat + round8 (4 * y.a.n) ≤ y.a.rl.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; have := hφ.1
      rw [h4n] at this; unfold round8; omega
    have hsd : s.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.i := by
      apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut (.loop 0 y.σ y.x y.φ y.a.e [])
    · refine ⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hr], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
        by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [← hS, h14], he,
        ?_, by show s.regs.rsi.toBitVec.toNat = y.a.n - 0; omega,
        by show s.regs.rdx.toBitVec.toNat = y.a.i + 0; omega, hφ.2, Nat.zero_le _, rfl, hin,
        by rw [hr]; exact hal, by rw [hr]; exact hneed', by rw [hr]; exact harea, hlo, htop, rfl, hrep,
        ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hlive, by simp, hacc, hroom, hround, hracc⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.e
      simp only [BitVec.toNat_setWidth] at hdi ⊢; omega
    · rw [h4n, hS] at hm
      have e40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by bv_omega
      have e32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
      have e24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      have e16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
      have e8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
      have e48 : s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
      simp only [FrameW, RoomL, wtTop, hr, e40, e32, e24, e16, e8, List.map_nil, List.length_nil, Nat.mul_zero,
        Nat.sub_zero, IbList, X86WP.Heap.pointsToWords32_nil, BitVec.add_zero, emp_sepConj]
      rw [memRegion_split_below (n := 8) hl48, e48, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hsd]
      xsep hm
    · show y.a.n - 0 < 2 ^ 64; omega

/-! ## The loop -/

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd c : Nat) (hc : 48 + c ≤ nd)
    (hwhnf : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hfv : (mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hinst : (inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (y : KArgs T.V WtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (j : Nat) (σm : RState) (xm : KImg T.V) (φm : Nat) (em : Handle) (out : List Handle) :
    (cuts T nd y R ra t).Region ((whnfTeleK T nd).Outcome 0 y R ra t) (.loop j σm xm φm em out) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hSa, he, hbx, hbp, h12, h13, hmn, hlen, hin, hal, hneed,
    harea, hlo, htop, hrun, hrep, hgeo, hext, hφ, hext_pk, hem, hout, hacc, hroom, hround, hracc⟩ := hpre
  have ht48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨hem0, -, -, -, hem32⟩ := wt_live hrep.1 hem
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hφt : φm ≤ fuelTop := by omega
  obtain ⟨hfr, hfw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [← hsp] at hfr hfw
  rw [← hsp]
  simp only [FrameW]
  xrun hk
  tcallK hwhnf with (⟨y.S, y.B, y.fe, xm, σm, φm, y.e, y.lo, y.lim, ⟨em, y.a.i + j⟩⟩ : KArgs T.V HD) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨wt_zext32 hbx hem32, h12, hem⟩
  case hrep => exact hrep
  case hn => show φm ≤ knotFuel; rw [← fuelTop_eq]; exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15 hkept,
      wt_end hm' (by xent)⟩))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    have hr1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
    have hl1 : LiveE σ1.store v1 := hres1.2
    obtain ⟨hv0, hv3, -, hv1l, hv32⟩ := wt_live hrep1.1 hl1
    obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hl1
    have hG1 : KGeom T.V y.x x1 := hgeo.trans hgeo1
    have hacc1 : KAcc T.V y.S y.B x1 := hacc.of_geom hgeo1
    have hBw : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
    rw [KCells_arena, hB]
    xrun hk
    all_goals (try (xend; exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, by first | rfl | exact hdf,
      hkept⟩, wt_end hm (by xent)⟩))
    ·
      have hz : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
      have hjn : j < y.a.n := by
        have h1 : s.regs.rbp.toBitVec ≠ 0#64 := by simpa using hz
        have h2 : s.regs.rbp.toBitVec.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have ht7 : BitVec.setWidth 32 (BitVec.setWidth 8 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32)) = 7#32 := by
        assumption
      rw [hr1, wt_tag hrep1.1.arena hv] at ht7
      obtain ⟨dom, body, rfl⟩ : ∃ dom body, ev = .forallE dom body := by
        cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at ht7 ⊢
      obtain ⟨hf1, hf2⟩ : x1.img.us.getD (v1 + 1) 0 = BitVec.ofNat 32 dom ∧
          x1.img.us.getD (v1 + 2) 0 = BitVec.ofNat 32 body := viewE_fields hrep1.1.arena hv
      obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hrep1.1.wf hv (Or.inr (Or.inr rfl))
      have hd32 := lt32_of_le hd3 hv32
      have hb32 := lt32_of_le hb3 hv32
      have hdomv : x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 dom := by
        rw [hr1]; exact hf1
      have hbodyv : x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 body := by
        rw [hr1]; exact hf2
      have hr8 : 4 * y.a.n ≤ round8 (4 * y.a.n) := by unfold round8; omega
      have hrc : s.regs.r12.toBitVec - BitVec.ofNat 64 y.a.i = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hea : y.a.rt + BitVec.ofNat 64 (4 * out.length) =
          s.regs.r13.toBitVec + (s.regs.r12.toBitVec - BitVec.ofNat 64 y.a.i) * 4#64 := by
        rw [hrc, h13, hlen]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hww : WrOK (s.regs.r13.toBitVec + (s.regs.r12.toBitVec - BitVec.ofNat 64 y.a.i) * 4#64) 4 := by
        rw [← hea]
        refine hracc.2.2.2.within ?_
        rw [show y.a.rt + BitVec.ofNat 64 (4 * out.length) - y.a.rt = BitVec.ofNat 64 (4 * out.length) by
          bv_omega, BitVec.toNat_ofNat, hlen]
        have := hroom.le2; omega
      have hφ1' : φ1 ≤ φm := hφ1
      have hX1 : σm.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      simp only [RoomL]
      rw [hea]
      xrun hk
      tcallK hfv with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.i + j, dom⟩⟩ : KArgs T.V NH)
        (frame := F2)
      case hmem =>
        simp only [KAt]
        rw [KCells_arena, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨h12, ?_, hdl⟩
        show (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = dom
        rw [hdomv, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; omega
      case htop => show φ1 ≤ fuelTop; omega
      case hlo => exact hlo
      case hneed => show y.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15 hkept,
          wt_end hm' (by xent)⟩))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have hr2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
        have hl2 : LiveE σ2.store v2 := hres2.2
        obtain ⟨-, -, -, -, hv232⟩ := wt_live hrep2.1 hl2
        have hφ2' : φ2 ≤ φ1 := hφ2
        have hX2 : σ1.store.Ext σ2.store := hext2
        have hX2_pk := hext2_pk
        have hG2 : KGeom T.V y.x x2 := hG1.trans hgeo2
        xrun hk
        tcallK hinst with (⟨y.S, y.B, y.fe, x2, σ2, φ2, y.e, y.lo, y.lim, ⟨body, v2, 0⟩⟩ : KArgs T.V HHN)
          (frame := F3)
        case hmem =>
          simp only [KAt]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          refine ⟨?_, wt_zext32 hr2 hv232, rfl, LiveE.ext hX2 hbl, hl2⟩
          show (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = body
          rw [hbodyv]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        case hrep => exact hrep2
        case hn => show φ2 ≤ fuelTop; omega
        case htop => show φ2 ≤ fuelTop; omega
        case hlo => exact hlo
        case hneed => show y.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact hacc.of_geom (hgeo1.trans hgeo2)
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15 hkept,
            wt_end hm' (by xent)⟩))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          simp only [KAt]
          have hr3 : s3.regs.rax.toBitVec.toNat = v3 := hres3.1
          have hl3 : LiveE σ3.store v3 := hres3.2
          obtain ⟨-, -, -, -, hv332⟩ := wt_live hrep3.1 hl3
          have hφ3' : φ3 ≤ φ2 := hφ3
          have hX3 : σ2.store.Ext σ3.store := hext3
          have hX3_pk := hext3_pk
          have hw : (T.K y.fe fuelTop false).whnf (y.a.i + j) em σm = .ok (v1, σ1) := by
            rw [← he]; exact hm1
          have hrun3 : @whnfTelescopeF2 RState T.I y.a.mode y.fe y.a.i y.a.n y.a.e [] y.σ =
              @whnfTelescopeF2 RState T.I y.a.mode y.fe (y.a.i + (j + 1)) (y.a.n - (j + 1)) v3 (out ++ [dom]) σ3 := by
            rw [hrun, show y.a.n - j = (y.a.n - (j + 1)) + 1 by omega,
              tele_pi T y.a.mode y.fe (y.a.i + j) (y.a.n - (j + 1)) em out hw hv hm2 hm3]
            rfl
          xrun hk
          xcut (.loop (j + 1) σ3 x3 φ3 v3 (out ++ [dom]))
          · refine ⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hSa, he, wt_zext32 hr3 hv332, ?_, ?_, h13, by omega,
              by simp [hlen], hin, hal, hneed, harea, hlo, htop, hrun3, hrep3, hG2.trans hgeo3,
              hext.trans (hX1.trans (hX2.trans hX3)), by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hX1.trans (hX2.trans hX3)) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 (hX2.trans hX3) hX1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hX3 hX2_pk hX3_pk))), hl3, ?_,
              hacc.of_geom (hgeo1.trans (hgeo2.trans hgeo3)), hroom, hround, hracc⟩
            · show (s.regs.rbp.toBitVec - 1#64).toNat = y.a.n - (j + 1)
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            · show (s.regs.r12.toBitVec + 1#64).toNat = y.a.i + (j + 1)
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · intro d hd
              rcases List.mem_append.1 hd with hd | hd
              · exact LiveE.ext (hX1.trans (hX2.trans hX3)) (hout d hd)
              · rw [List.mem_singleton] at hd; rw [hd]; exact LiveE.ext (hX2.trans hX3) hdl
          · rw [hdomv, ← hea] at hm
            have ea2 : y.a.rt + BitVec.ofNat 64 (4 * out.length) + 4#64 =
                y.a.rt + BitVec.ofNat 64 (4 * (out.length + 1)) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hsz : round8 (4 * y.a.n) - 4 * out.length - 0 - 4 = round8 (4 * y.a.n) - 4 * (out.length + 1) := by
              omega
            rw [ea2, hsz] at hm
            rw [← hsp]
            simp only [FrameW, RoomL, IbList, u32s, List.map_append, List.map_cons, List.map_nil,
              List.length_append, List.length_cons, List.length_nil, List.length_map,
              X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
              sepConj_emp]
            xsep hm
          · omega
    ·
      have hz : s.regs.rbp.toBitVec = 0#64 := by assumption
      have hjn : j = y.a.n := by
        have := congrArg BitVec.toNat hz; simp only [BitVec.toNat_ofNat] at this; omega
      have ht3 : BitVec.setWidth 32 (BitVec.setWidth 8 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32)) = 3#32 := by
        assumption
      rw [hr1, wt_tag hrep1.1.arena hv] at ht3
      obtain ⟨u, rfl⟩ : ∃ u, ev = .sort u := by
        cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at ht3 ⊢
      have hfo : u64At x1.img.us (v1 + 2) = pack u 0 := viewE_fields hrep1.1.arena hv
      obtain ⟨hul, hu32'⟩ := wt_sortL hrep1.1.wf hv
      have hu32 := lt32 hu32'
      obtain ⟨hu2, -⟩ := u64At_pack hfo hu32 (by decide)
      have hax : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u := by
        rw [hr1]; exact unit_val hu2 hu32
      have hX1 : σm.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hφ1' : φ1 ≤ φm := hφ1
      have hw : (T.K y.fe fuelTop false).whnf (y.a.i + j) em σm = .ok (v1, σ1) := by
        rw [← he]; exact hm1
      have hrun' : @whnfTelescopeF2 RState T.I y.a.mode y.fe y.a.i y.a.n y.a.e [] y.σ = .ok ((out, u), σ1) := by
        rw [hrun, show y.a.n - j = 0 by omega]
        exact tele_sort T y.a.mode y.fe (y.a.i + j) em out hw hv
      have htb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp, BitVec.sub_add_cancel]
      xend
      refine tele_out_ret T nd out u σ1 x1 φ1 ?hrsp ?hdf ?hsv ?hkept ?hres ?hlen ?hrdx ?hround ?hmem
      case hdf => rfl
      case hsv => exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
      case hkept => exact hkept
      case hres =>
        refine ⟨hrun', ⟨?_, hul, fun d hd => LiveE.ext hX1 (hout d hd)⟩, hrep1, hG1, hext.trans hX1, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX1 hext_pk hX1_pk)⟩
        exact hax
      case hlen => omega
      case hrdx => exact h13
      case hround => exact hround
      case hrsp =>
        show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [htb, BitVec.add_assoc]; rfl
      case hmem =>
        rw [htb]
        refine wt_ret_mem (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
          (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (v5 := BitVec.ofNat 64 y.a.i)
          (A := KCells T.V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e) (C := RoomL y.a out)
          (by rw [← htb]; omega) (SepProp.Satisfies.mono ?_ hm)
        rw [KCells_arena, ← hB]
        xent

end ConLecheX86.F2.Prove.F11.Leaf.WhnfTele

namespace ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf

/-! ## The theorem -/

/-- **`ib_whnf_tele` meets `whnfTeleK T nd`** (M4b's `whnfTelescope` at the tier's context, entered at the plain
tower) on every host that holds its code, at every placement `k`, when the code at its four callees meets their
contracts (`ib_alloc`; the knot's `whnf`; `st_mk_fvar`, `inst1` with need `c`; `48 + c ≤ nd`). The statement is
`Stated.ib_whnf_tele_meets`'s. -/
theorem ib_whnf_tele_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_whnf_tele k)
    (c nd : Nat) (hnd : 48 + c ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hwh : (whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hfv : (mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele") := by
  rw [← WhnfTeleCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
    | .entry => r_entry T hk nd (by omega) hal x R ra t
    | .loop j σm xm φm em out => r_loop T hk nd c hnd hwh hfv hi1 x R ra t j σm xm φm em out) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
