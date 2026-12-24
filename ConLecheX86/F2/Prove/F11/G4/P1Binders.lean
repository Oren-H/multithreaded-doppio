import ConLecheX86.F2.Prove.F11.G4.P1MotVar
import ConLecheX86.F2.Prove.F11.G4.P1GetD
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code)

/-- Unit `h + 3` of a live `fvar` node `h` (the u32 at byte 12, `movl 12(%r15,%rdx,4)`): its type. -/
theorem fvar_ty_word' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) :
    img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 ty := by
  have hf : u64At img.us (h + 2) = pack i ty := ConLecheX86.F2.Prove.F11.viewE_fields hok.arena hv
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have hfit := hok.wf.fits h ent he
  rw [hn] at hfit
  simp only [Node.fits, decide_eq_true_eq] at hfit
  rw [← WordsU.u64At_hi img.us (h + 2), hf]
  exact pack_hiU hfit

/-- **The binders' run** (`xs.mapM classBinder`, no state change): every handle a live expression, the answer is
`xs.map (fvarTyP st)`. -/
theorem binders_run' {σ : Type} [IndCtx σ] (s : σ) :
    ∀ (ifs : List Handle), (∀ h ∈ ifs, LiveE (IndCtx.store s) h) →
      (ifs.mapM classBinder : AM σ (List Handle)) s = .ok (ifs.map (Dread.fvarTyP (IndCtx.store s)), s)
  | [], _ => rfl
  | h :: hs, hl => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.1 (hl h (List.mem_cons_self ..))
    have ih := binders_run' s hs (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have h1 := Dread.fvarTypeD_run (σ := σ) (s := s) hv
    simp only [List.mapM_cons, classBinder, List.map_cons]
    show ((fvarTypeD h).run s >>= fun (p : Handle × σ) => _) = _
    rw [h1]
    simp only [bind, Except.bind, StateT.bind, ih]; rfl

/-- The tag byte of a live expression node (the low byte of unit `h`, `movzbl 0(%r15,%rdx,4)`), zero-extended to
32 bits. -/
theorem tag32' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have ht := ConLecheX86.F2.Prove.F11.viewE_tag hok.arena hv
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by
    cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h0 : (img.us.getD h 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e e) := ht
  lia

/-- Not an fvar (tag byte not 2): the binder is the handle itself. -/
theorem binder_nf' {st : Store} {h : Nat} {e : NodeE} (hv : st.viewE? h = some e)
    (ht : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) == 2#32) = false) :
    Dread.fvarTyP st h = h := by
  cases e with
  | fvar i ty => simp [ConLecheX86.Prove.Store.tagOf] at ht
  | _ => simp [Dread.fvarTyP, hv]

/-- An fvar (tag byte 2): the u32 at byte 12 is the binder. -/
theorem binder_fv' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 2#32) :
    img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 (Dread.fvarTyP st h) := by
  cases e with
  | fvar i ty => rw [fvar_ty_word' hok hv]; simp [Dread.fvarTyP, hv]
  | _ => simp [ConLecheX86.Prove.Store.tagOf] at ht

/-- An fvar (tag byte 2) lies in six units of the arena (3 words): its type unit `h + 3` is inside. -/
theorem fvar_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 2#32) :
    h + 4 ≤ img.us.length := by
  have hs := (ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv).2
  cases e with
  | fvar i ty =>
    simp [Node.units, Node.small, Node.words] at hs
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 6) h) hs
  | _ => simp [ConLecheX86.Prove.Store.tagOf] at ht

/-- The binder of a live expression is a live expression, at most the handle. -/
theorem binder_live {st : Store} (hwf : st.WF) {h : Nat} (hl : LiveE st h) :
    LiveE st (Dread.fvarTyP st h) ∧ Dread.fvarTyP st h ≤ h := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  cases e with
  | fvar i ty =>
    have := echildF hwf hv
    simp only [Dread.fvarTyP, hv]
    exact ⟨this.1, Nat.le_trans (Nat.le_add_right _ 3) this.2⟩
  | _ => simp only [Dread.fvarTyP, hv]; exact ⟨hl, Nat.le_refl _⟩

variable [XHost] (T : TierI)

/-- The reduction state's cells besides the arena (P5's `KRest'`). -/
def KRestB (S B : BitVec 64) (x : KImg T.V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    T.V.T.cells S x.tv ∗ T.V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ T.V.keptCells S B x.kept

omit [XHost] in
theorem kcells_eqB (S B : BitVec 64) (x : KImg T.V) :
    ConLecheX86.F2.Prove.F7.KCells T.V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestB T S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRestB, sepConj_assoc]

/-! ## The cut table -/

/-- The list's bytes, rounded up to 8 (what `ib_alloc(4n)` reserves). -/
abbrev nbB (a : IArgs T BindA) : Nat := round8 (4 * a.a.xs.length)

abbrev bw (a : IArgs T BindA) (j : Nat) : List (BitVec 32) :=
  u32l ((a.a.xs.take j).map (Dread.fvarTyP a.σ.store))

inductive CutB | entry | loop (j : Nat)

/-- The facts at the loop head. -/
def BRegs (a : IArgs T BindA) (t s : MachineData) (j : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rbx.toBitVec = a.a.L ∧
    s.regs.rbp.toBitVec.toNat = a.a.xs.length ∧ s.regs.r12.toBitVec = a.rt ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (bindC T).args a t ∧ (bindC T).acc a t ∧
    4 * a.a.xs.length ≤ a.rl.toNat - a.rt.toNat ∧ s.regs.rcx.toBitVec.toNat = j ∧ j ≤ a.a.xs.length

/-- The memory at the loop head. -/
def bMem (a : IArgs T BindA) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (s : MachineData) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
    KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb (a.rt + BitVec.ofNat 64 (nbB T a)) a.rl ∗ HsRO a.a.L a.a.xs ∗
    X86WP.Heap.pointsToWords32 a.rt (bw T a j) ∗ memRegion (a.rt + BitVec.ofNat 64 (4 * j)) (nbB T a - 4 * j) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cutsB (a : IArgs T BindA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutB where
  lab | .entry => "ib_gen_binders" | .loop _ => "ib_gen_binders__loop"
  pre
    | .entry => fun s => s = t ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (bindC T).args a s ∧ (bindC T).acc a s ∧
        s.df = false
    | .loop j => fun s => BRegs T a t s j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((bindC T).pre a t.noMem ∗ R))
    | .loop j => fun s => SepProp.Satisfies (bMem T a R ra t j s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop j => fun _ => a.a.xs.length - j + 1

theorem b_entry {k : Nat} (hk : XInfixAt code k) (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T BindA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsB T a R ra t).Region ((bindC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hal, hargs, hacc, hdf⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hn32, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hfacts : (∀ x ∈ a.a.xs, x < 2 ^ 32) ∧ RdOK a.a.L (4 * a.a.xs.length) := by
    simp only [bindC, bindSig] at hmem
    delta ibC MachineData.noMem at hmem
    dsimp only at hmem
    rw [hsRO_eq] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsub16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsub24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hfr : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
          memRegion a.lo ((s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia)]
    have e1 : s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat = (s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat := by
      rw [hsub8]
    rw [e1, memRegion_split_below (n := 8) (by rw [hsub8]; lia)]
    have e2 : (s.regs.rsp.toBitVec - 8#64).toNat - 8 - a.lo.toNat =
        (s.regs.rsp.toBitVec - 16#64).toNat - a.lo.toNat := by rw [hsub8, hsub16]; lia
    rw [e2, show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      memRegion_split_below (n := 8) (by rw [hsub16]; lia)]
    have e3 : (s.regs.rsp.toBitVec - 16#64).toNat - 8 - a.lo.toNat =
        (s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat := by rw [hsub16, hsub24]; lia
    rw [e3, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hlo' : s.regs.rsp.toBitVec - 24#64 -
      BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hsub24]; lia
  generalize hO : (bindC T).Outcome 0 a R ra s = O
  simp only [bindC, bindSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [hfr]
  have hrdi : (s.regs.rsi.toBitVec * 4#64).toNat = 4 * a.a.xs.length := by
    rw [BitVec.toNat_mul, hsi]; simp only [BitVec.toNat_ofNat]; lia
  xrun hk
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat
  case hroom => rw [hsub24]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14'']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14'', h14]; exact hra
  case hstk =>
    have := (harea.below (n := 32) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ ⟨rfl, rfl, rfl, rfl⟩ ?_
    · rw [F7.callEntry_r14]
    · rw [F7.callEntry_r15]
    · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb' h0))
  case hret =>
    intro s3 hres3
    have hrax3 : s3.regs.rax.toBitVec = a.rt := hres3.1
    refine wpS_sat_pure' (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_r14'', callEntry_rdi'', hrdi] at hal1 ⊢
    rw [hlo', h14]
    xrun hk
    xcut (.loop 0)
    · refine ⟨?_, hdi, hsi, hrax3, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hal1.1, rfl,
        Nat.zero_le _⟩
      · show s.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · first | rfl | exact hdf | assumption
    · simp only [bMem, bw, List.take_zero, List.map_nil, u32l, X86WP.Heap.pointsToWords32_nil, Nat.mul_zero,
        Nat.sub_zero, BitVec.add_zero, emp_sepConj]
      rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
    · show a.a.xs.length - 0 + 1 < 2 ^ 64
      lia

set_option maxHeartbeats 4000000 in
theorem b_loop {k : Nat} (hk : XInfixAt code k) (a : IArgs T BindA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cutsB T a R ra t).Region ((bindC T).Outcome 0 a R ra t) (.loop j) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, h12, h13, h14', h15', hdf, hkept, hal, hargs, hacc, hfit, hrcx, hj⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hn32, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hfacts : (∀ x ∈ a.a.xs, x < 2 ^ 32) ∧ RdOK a.a.L (4 * a.a.xs.length) := by
    simp only [bMem] at hmem
    rw [hsRO_eq] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  have hE : HsRO a.a.L a.a.xs = (a.a.L ↦₃₂ᵣ* u32l a.a.xs) := by
    rw [hsRO_eq, pure_sepConj_of_true hfacts]
  have hrdL : RdOK s.regs.rbx.toBitVec (4 * (u32l a.a.xs).length) := by
    rw [hrbx, u32l, List.length_map]; exact hfacts.2
  have hneed' : a.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsr32 : RdOK s.regs.rsp.toBitVec 32 := by
    have hg := (harea.guard (slack := 24) (by lia)).1
    rwa [htsp, show s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hg
  generalize hO : (bindC T).Outcome 0 a R ra t = O
  simp only [bMem]
  rw [hE, ← hrbx]
  xrun hk
  case ht.h.h.h.h.h =>
    rename_i heq
    have hjn : j = a.a.xs.length := by
      have := congrArg BitVec.toNat heq; rw [hrcx, hrbp] at this; exact this
    xend
    rw [← hO]
    have hok := hrep.1
    have hrun : @List.mapM (AM RState) _ Handle Handle (@classBinder RState T.I) a.a.xs a.σ =
        .ok (a.a.xs.map (Dread.fvarTyP a.σ.store), a.σ) := by
      have h := @binders_run' RState T.I a.σ a.a.xs (by rw [T.store_eq]; exact hlive)
      rw [T.store_eq] at h
      exact h
    have hnb : nbB T a ≤ a.rl.toNat - a.rt.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2
      simp only [nbB, round8]; lia
    have hrt' : (a.rt + BitVec.ofNat 64 (nbB T a)).toNat = a.rt.toNat + nbB T a := by
      have := hroom.le2; have := a.rl.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hroom' : IbRoomOK a.rb (a.rt + BitVec.ofNat 64 (nbB T a)) a.rl := by
      refine ⟨?_, ?_, ?_, hroom.al_lim⟩ <;> rw [hrt']
      · have := hroom.le1; lia
      · have := hroom.le2; lia
      · have := hroom.al_top; simp only [nbB, round8]; lia
    have hres : ∀ h ∈ a.a.xs.map (Dread.fvarTyP a.σ.store), LiveE a.σ.store h := by
      intro h hh
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
      exact (binder_live hok.wf (hlive x hx)).1
    have hv32 : ∀ h ∈ a.a.xs.map (Dread.fvarTyP a.σ.store), h < 2 ^ 32 := by
      intro h hh
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
      exact Nat.lt_of_le_of_lt (binder_live hok.wf (hlive x hx)).2 (hfacts.1 x hx)
    have hrdv : RdOK a.rt (4 * (a.a.xs.map (Dread.fvarTyP a.σ.store)).length) :=
      RdOK.within (RdOK.of_wr hra.2.2.2) (by rw [BitVec.sub_self, BitVec.toNat_zero, List.length_map]; lia)
    have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      have := hneed'
      rw [htsp, BitVec.toNat_add] at this ⊢
      simp only [BitVec.toNat_ofNat] at this ⊢
      lia
    have e1 : memRegion s.regs.rsp.toBitVec 24 =
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 :=
      memRegion_split _ 8 16 (by lia)
    have e2 : memRegion (s.regs.rsp.toBitVec + 8#64) 16 =
        memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64 + 8#64) 8 :=
      memRegion_split _ 8 8 (by lia)
    have hfr2 : memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) =
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ (memRegion s.regs.rsp.toBitVec 8 ∗
          (memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8)) := by
      rw [show t.regs.rsp.toBitVec.toNat - a.lo.toNat = (s.regs.rsp.toBitVec.toNat - a.lo.toNat) + 24 by lia,
        memRegion_split _ _ _ (by have := t.regs.rsp.toBitVec.isLt; lia),
        show a.lo + BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = s.regs.rsp.toBitVec by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have := s.regs.rsp.toBitVec.isLt
          lia,
        e1, e2, show s.regs.rsp.toBitVec + 8#64 + 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
    rw [hjn] at hm'
    simp only [bw, List.take_length] at hm'
    rw [hrbx] at hm'
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (a.a.xs.map (Dread.fvarTyP a.σ.store)) a.σ a.x a.φ (a.rt + BitVec.ofNat 64 (nbB T a)) ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, h13, h14', h15'⟩ hkept
      ⟨hrun, hres, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl,
        by rw [hrt']; lia, hroom'⟩ ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [bindSig]
      rw [pure_sepConj_of_true ⟨h12, hrt'⟩, hsOut_eq, pure_sepConj_of_true ⟨hv32, hrdv⟩, hE, hfr2]
      rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 from htsp]
      simp only [nbB] at hm' ⊢
      xsep hm'
  all_goals (try (apply RdOK.within hsr32; dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  case h.hf =>
    rename_i hne
    have hjl : j < a.a.xs.length := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.lt_or_ge j a.a.xs.length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrcx, hrbp]; lia)) this
    have hidx : s.regs.rcx.toBitVec.toNat < (u32l a.a.xs).length := by rw [u32l, List.length_map]; lia
    obtain ⟨hh, hhe⟩ : ∃ hh : Nat, (a.a.xs[j] : Nat) = hh := ⟨_, rfl⟩
    have hlv : LiveE a.σ.store hh := hhe ▸ hlive _ (List.getElem_mem hjl)
    obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlv
    have hok := hrep.1
    have hvj : (u32l a.a.xs).getD s.regs.rcx.toBitVec.toNat 0#32 = BitVec.ofNat 32 hh := by
      rw [← hhe]; simp [u32l, List.getD_eq_getElem?_getD, hrcx, hjl]
    have hl32 : hh < 2 ^ 32 := hhe ▸ hfacts.1 _ (List.getElem_mem hjl)
    have hidxA : (BitVec.setWidth 64 ((u32l a.a.xs).getD s.regs.rcx.toBitVec.toNat 0#32)).toNat = hh := by
      rw [hvj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32, Nat.mod_eq_of_lt (by lia)]
    have hrB : s.regs.r15.toBitVec = a.B := by rw [h15']; exact h15
    have hrA : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [hrB]; exact hka.1.2.1
    obtain ⟨-, hspan⟩ := ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv
    have hup := Node.units_pos (.e e)
    have hsp2 : hh + 1 ≤ a.x.img.us.length := Nat.le_trans (Nat.add_le_add_left hup hh) hspan
    have hwsl : a.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf.cap_le
    have hnb : nbB T a ≤ a.rl.toNat - a.rt.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2
      simp only [nbB, round8]; lia
    have hnb4 : 4 * a.a.xs.length ≤ nbB T a := by simp only [nbB, round8]; lia
    have hea : s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64 = a.rt + BitVec.ofNat 64 (4 * j) := by
      rw [h12]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]; lia
    have hwj : WrOK (s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [hea]; exact hra.2.2.2.sub _ _ (by lia)
    have hsplit : memRegion (a.rt + BitVec.ofNat 64 (4 * j)) (nbB T a - 4 * j) =
        memRegion (s.regs.r12.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 ∗
          memRegion (a.rt + BitVec.ofNat 64 (4 * (j + 1))) (nbB T a - 4 * (j + 1)) := by
      rw [show nbB T a - 4 * j = 4 + (nbB T a - 4 * (j + 1)) by lia, memRegion_split _ _ _ (by
        have := hroom.le2; have := a.rl.isLt; lia), hea]
      congr 2
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; lia
    have hbwl : (bw T a j).length = j := by
      simp only [bw, u32l, List.length_map, List.length_take, Nat.min_eq_left hj]
    rw [words32RO_splitB _ s.regs.rcx.toBitVec _ hidx, hsplit]
    rw [kcells_eqB, show X86WP.Heap.pointsToWords32 a.B a.x.img.us =
      X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec a.x.img.us by rw [hrB]]
    xrun hk
    case ht.h.h =>
      rename_i htag
      have htv := tag32' hok hv
      rw [hidxA, htv] at htag
      have hbn := binder_nf' hv htag
      xcut (.loop (j + 1))
      · exact ⟨htsp, hrbx, hrbp, h12, h13, h14', h15', hdf, hkept, hal, hargs, hacc, hfit, hj1, by lia⟩
      · rw [← words32RO_splitB _ s.regs.rcx.toBitVec _ hidx, hrB, ← kcells_eqB, hea, hvj] at hm
        have htk : bw T a (j + 1) = bw T a j ++ [BitVec.ofNat 32 hh] := by
          simp only [bw, u32l]
          rw [List.take_add_one, List.getElem?_eq_getElem hjl]
          simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, hhe, hbn]
        simp only [bMem]
        rw [htk, X86WP.Heap.WordList.words32_append, hE, ← hrbx, hbwl]
        simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
        xsep hm
      · show a.a.xs.length - (j + 1) + 1 < a.a.xs.length - j + 1
        lia
    case h.h.h.hf =>
      rename_i htag
      have htv := tag32' hok hv
      rw [hidxA, htv] at htag
      have hfv := binder_fv' hok hv htag
      have hsp4 : hh + 4 ≤ a.x.img.us.length := fvar_span hok hv htag
      xrun hk
      xcut (.loop (j + 1))
      · exact ⟨htsp, hrbx, hrbp, h12, h13, h14', h15', hdf, hkept, hal, hargs, hacc, hfit, hj1, by lia⟩
      · rw [← words32RO_splitB _ s.regs.rcx.toBitVec _ hidx, hrB, ← kcells_eqB, hea, hidxA] at hm
        simp only [hfv] at hm
        have htk : bw T a (j + 1) = bw T a j ++ [BitVec.ofNat 32 (Dread.fvarTyP a.σ.store hh)] := by
          simp only [bw, u32l]
          rw [List.take_add_one, List.getElem?_eq_getElem hjl]
          simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, hhe]
        simp only [bMem]
        rw [htk, X86WP.Heap.WordList.words32_append, hE, ← hrbx, hbwl]
        simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
        xsep hm
      · show a.a.xs.length - (j + 1) + 1 < a.a.xs.length - j + 1
        lia

theorem binders_meets_code {k : Nat} (hk : XInfixAt code k)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsB T x R ra t).runs_label
    (fun | .entry => b_entry T hk hal0 x R ra t | .loop j => b_loop T hk x R ra t j)
    .entry rfl ⟨rfl, hal, hargs, hacc, hdf⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.P1
