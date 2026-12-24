import ConLecheX86.Hand.F2.Prove.F9.UcTopSpecR
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkX
import ConLecheX86.Hand.F2.Prove.F9.UnresMark
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.F5c.LiftGap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.F9.Uc.CrForm

namespace ConLecheX86.F2.Prove.F9.Uc.CvR
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

/-! ## The outcomes -/

omit [XHost] in
/-- The cells after the call, with the facts of the store and image left, are the contract's post. -/
theorem post_intro {x : CArgs} {st' : Store} {img' : StoreImg2} {gen' : BitVec 32} {aws' : List (BitVec 64)}
    {f' : Nat} {r : BitVec 64}
    (hφ : resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some (true, st') ∧
      StoreImgOK2 st' img' ∧ ConLecheX86.F2.Prove.Kept.Fresh.FreshWords x.st x.img img' ∧
      aws'.length = aWords ∧ StampsLe gen' aws' ∧ f' ≤ x.f) :
    TopCells { x with st := st', img := img' } gen' aws' f' r ⊢
      ∃∗ st'' : Store, ∃∗ img'' : StoreImg2, ∃∗ gen'' : BitVec 32, ∃∗ aws'' : List (BitVec 64), ∃∗ f'' : Nat,
        ⌜resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some (true, st'') ∧
          StoreImgOK2 st'' img'' ∧ ConLecheX86.F2.Prove.Kept.Fresh.FreshWords x.st x.img img'' ∧
          aws''.length = aWords ∧ StampsLe gen'' aws'' ∧ f'' ≤ x.f⌝ ∗
        TopCells { x with st := st'', img := img'' } gen'' aws'' f'' r :=
  X86WP.Heap.Entails.sepExists_right st'
    (X86WP.Heap.Entails.sepExists_right img'
      (X86WP.Heap.Entails.sepExists_right gen'
        (X86WP.Heap.Entails.sepExists_right aws'
          (X86WP.Heap.Entails.sepExists_right f' (SepProp.pure_intro hφ)))))

/-- **The return** of `cv_resolve` (after the `popq %rbx`, nothing pushed). -/
theorem cv_ret {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    {gen' : BitVec 32} {aws' : List (BitVec 64)} {f' : Nat}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some (true, st') ∧
      StoreImgOK2 st' img' ∧ ConLecheX86.F2.Prove.Kept.Fresh.FreshWords x.st x.img img' ∧
      aws'.length = aWords ∧ StampsLe gen' aws' ∧ f' ≤ x.f)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (TopCells { x with st := st', img := img' } gen' aws' f' t.regs.rsp.toBitVec ∗ R)) :
    cvCR.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨st', hφ.1⟩⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  exact SepProp.sepConj_mono_left (post_intro hφ)

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (entails_anyHeap _)) hm

/-- **An end** of `cv_resolve`: a give-up whose class is the model's. -/
theorem cv_end {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : ConLecheX86.Prove.Exit.GiveUpAt t.noMem a st.noMem) (hcl : ClassAt (cvExitM x) a)
    (hm : st.dmem ⊨ anyHeap ∗ R) : cvCR.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, hcl⟩, hm⟩

/-- **The class of the end carries over** when `consts_resolve` answered `false`: `cv_resolve`'s exit is then
`unres_class`' own (`cvExit` reads `ucExit` through `getD`). -/
theorem class_false {x : CArgs} {a : Int64}
    (hb : constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some false)
    (h : ClassAt (ucExit x) a) : ClassAt (cvExit x) a := by
  have e : cvExit x = some ((ucExit x).getD .exhausted) := by simp only [cvExit, hb]
  rcases h with h | ⟨e', he, ha⟩
  · exact Or.inl h
  · exact Or.inr ⟨e', by rw [e, he]; rfl, ha⟩

/-- **The class of the end carries over** when the marking walk's answer is `false`: `cv_resolve`'s exit is
`unres_class`' own at the store with ANY R set, the model's (`v`) or the one that `res_mark` leaves (`vis'`), because
the class reads no mark (`ucExit_res`). -/
theorem class_false_mark {x : CArgs} {v vis' : HSet} {a : Int64}
    (hb : resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h =
      some (false, { x.st with res := v }))
    (h : ClassAt (ucExit { x with st := { x.st with res := vis' } }) a) : ClassAt (cvExitM x) a := by
  rw [ucExit_res] at h
  have e : cvExitM x = some ((ucExit x).getD .exhausted) := by simp only [cvExitM, hb, ucExit_res]
  rcases h with h | ⟨e', he, ha⟩
  · exact Or.inl h
  · exact Or.inr ⟨e', by rw [e, he]; rfl, ha⟩

/-- **The memory where `cv_resolve`'s frame is given back** (at the `retq` and at the tail jump): the callee's
return cell at `r - 16` and the popped `rbx` word at `r - 8` go back into the stack area `[lo, r)`, and the empty
grant of a reservation of 0 disappears. -/
theorem ret_mem {x : CArgs} {gen' : BitVec 32} {aws' : List (BitVec 64)} {f' : Nat} {R : SepProp}
    {r ra v : BitVec 64} (hlo : x.lo.toNat + 16 ≤ r.toNat) :
    memRegion (r - 16#64) 8 ∗ TopCells x gen' aws' f' (r - 16#64) ∗
        ((r - 8#64) ↦₆₄ v) ∗ (r ↦₆₄ ra) ∗ R ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗ (TopCells x gen' aws' f' r ∗ R) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_left (pointsTo64_memRegion _ v)))) ?_
  simp only [TopCells, F2.Prove.F9.Cr.TopCells, memRegion_zero, SepProp.emp_sepConj]
  rw [memRegion_split_below (lo := x.lo) (r := r) (n := 8) (by lia),
    show r.toNat - 8 - x.lo.toNat = (r - 8#64).toNat - x.lo.toNat by rw [e8],
    memRegion_split_below (lo := x.lo) (r := r - 8#64) (n := 8) (by lia),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 8#64).toNat - 8 - x.lo.toNat = (r - 16#64).toNat - x.lo.toNat by rw [e8, e16]; lia]
  xent

/-! ## The walk's facts at the call -/

/-- The ghost of `cv_resolve`'s call of `res_mark`: the store's R set is the visited set, the view's literal flags
are the walk's. -/
def rwArgsC (x : CArgs) : ConLecheX86.F2.Prove.Kept.Fresh.RArgs :=
  { st := x.st, vis := x.st.res, us := x.img.us, V := x.V, lN := natLitH x.st x.V x.V.wk,
    lS := litFlagsH x.st x.V x.V.wk, lit := x.lr, lim := x.lim, lo := x.lo, h := x.h }

/-- The ghost of `unres_class` after the walk: the store with the R set `vis`, the image with the units `us`. -/
def cxM (x : CArgs) (vis : HSet) (us : List (BitVec 32)) : CArgs :=
  { x with st := { x.st with res := vis }, img := { x.img with us := us } }

/-- The access facts of the call: only the arena's length is read, which the walk keeps. -/
theorem acc_fresh {x : CArgs} {us' : List (BitVec 32)} (hl : us'.length = x.img.us.length)
    (h : StoreAcc2 x.B x.S x.img) : StoreAcc2 x.B x.S { x.img with us := us' } := by
  exact h.of_geom hl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `unres_class`' arguments at the store and image the walk left (only the R set and header bits 10 changed). -/
theorem args_fresh {x : CArgs} {t : MachineData} {vis' : HSet} {us' : List (BitVec 32)}
    (hargs : TopArgs x t)
    (har : ConLecheX86.Prove.Store.ArenaOK2 { x.st with res := vis' } us')
    (hfw : ConLecheX86.F2.Prove.Kept.Fresh.FreshW x.st x.img.us us') :
    TopArgs { x with st := { x.st with res := vis' }, img := { x.img with us := us' } } t := by
  obtain ⟨h14, h15, hdi, hok, hrep, hnode, hhn, hhw, hhs, hsl, hlen, hstamps, hlim, hroom, hA, hf⟩ := hargs
  have hn : ConLecheX86.Prove.F7.LitOk.NamesAt ({ x.st with res := vis' } : Store) x.hs
      (ConLecheX86.Prove.F7.LitOk.slotsOf 2) := fun p hp =>
    ConLecheX86.Link.decodeN_ext (st := x.st) (st' := { x.st with res := vis' })
      ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩ (hhn.2.1 p hp)
  exact ⟨h14, h15, hdi, ConLecheX86.F2.Prove.Kept.Fresh.StoreImgOK2_res hok vis' us' har hfw,
    ConLecheX86.F2.Prove.F5c.Lift.Facts.EnvRep.step hrep
      (ConLecheX86.F2.Prove.F5c.Lift.Facts.WStep.of_fresh (k := 0) hok.wf2 hfw) vis',
    hnode, ⟨hhn.1, fun p hp => hn p hp,
      hhn.2.2⟩, hhw, hhs, hsl, hlen, hstamps, hlim, hroom, hA, hf⟩

/-! ## The cuts: one region, the whole function -/

inductive Cut | entry

def cuts (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "cv_resolve"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ cvCR.args x s ∧ cvCR.acc x s ∧ StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (cvCR.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The whole of `cv_resolve`, relative to `consts_resolve`, `res_mark` and `unres_class`. -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hC : ConLecheX86.F2.Prove.F9.Uc.CrForm.crTopXE.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hU : ucTopC.Meets 0 (Kraken.Labels.label! "unres_class"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (cvCR.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hargs, hrb⟩, hacc, hstk⟩ := hpre
  obtain ⟨h14, h15, hdi, hok, hrep, ⟨vnode, hnode⟩, hhn, hhw, hhs, hsl, hlen, hstamps, hlim, hroom, hA,
    hf⟩ := id hargs
  obtain ⟨hsa, hea, hhsR, h56, h532, h928, hAw, harea⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hrl := s.regs.rsp.toBitVec.isLt
  have hlo16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have e8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hn64 : x.e.n < 2 ^ 64 := by have := hrep.n_le; unfold COVL at this; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 16) hlo16
  have h14s : s.regs.r14.toBitVec = x.S := h14
  have h15s : s.regs.r15.toBitVec = x.B := h15
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hsa.1
  have h536 : RdOK (s.regs.r14.toBitVec + 536#64) 8 := RdOK.of_wr (hwS.within (by
    rw [show s.regs.r14.toBitVec + 536#64 - s.regs.r14.toBitVec = 536#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide))
  simp only [cvCR, TopCells, F2.Prove.F9.Cr.TopCells, EnvCells, StoreCells2, LitCell]
  rw [← hsp, ← h14s, ← h15s]
  rw [memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia)]
  rw [show s.regs.rsp.toBitVec.toNat - 8 - x.lo.toNat
      = (s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat by rw [e8]]
  rw [memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec - 8#64) (n := 8) (by lia)]
  xrun hk
  ·
    rename_i hz
    have hv0 : x.V.ovl = [] := (ConLecheX86.F2.Prove.F5c.Lift.Facts.ovl_iff hrep).mp hz
    obtain ⟨hl0, hl1⟩ := ConLecheX86.F2.Prove.F9.Cr.litWord_flags hhn hhw hv0
    have hsub16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hdec : (x.st.decodeE x.h).isSome := by
      unfold Store.node? at hnode
      cases hent : x.st.nodes[x.h]? with
      | none => rw [hent] at hnode; cases hnode
      | some ent =>
        rw [hent] at hnode
        have hn : ent.node = .e vnode := by simpa using hnode
        have hd := hok.wf2.decodes x.h ent hent
        rw [hn] at hd
        exact hd
    xcallHe hW with (rwArgsC x) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Kept.Fresh.resMarkX, ConLecheX86.F2.Prove.Kept.Fresh.resMarkXB,
        ConLecheX86.F2.Prove.Kept.Fresh.resWalkXB,
        ConLecheX86.F2.Prove.Kept.Fresh.resWalkCB, ConLecheX86.F2.Prove.Kept.Fresh.rwCells, rwArgsC, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, SepProp.emp_sepConj]
      rw [hsub16, show (s.regs.rsp.toBitVec - 8#64).toNat - 8 - x.lo.toNat
        = (s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat by rw [e8, e16]; lia]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [e8]; lia
    case hdf => first | exact hdf | simpa using hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Kept.Fresh.resMarkX, ConLecheX86.F2.Prove.Kept.Fresh.resMarkXB,
        ConLecheX86.F2.Prove.Kept.Fresh.resWalkXB,
        ConLecheX86.F2.Prove.Kept.Fresh.resWalkCB, rwArgsC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨hdi, hok.wf2, hok.arena, ConLecheX86.F2.Prove.F5c.Lift.Facts.nameOK_of_rep hrep hv0, hl0, hl1, hdec,
        by lia, BitVec.isLt _⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Kept.Fresh.resMarkX, ConLecheX86.F2.Prove.Kept.Fresh.resMarkXB,
        ConLecheX86.F2.Prove.Kept.Fresh.resWalkXB,
        ConLecheX86.F2.Prove.Kept.Fresh.resWalkCB, rwArgsC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      refine ⟨?_, ?_, ?_⟩
      · rw [h15s]; exact hsa.2.1
      · exact RdOK.of_wr hwS
      · exact ⟨by rw [hsub16]; exact harea.below (by lia), by rw [h15s]; exact hsa.nodes hok⟩
    case hstk =>
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;>
      · simp only [Reg64s.get64]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          BitVec.sub_self, BitVec.toNat_zero]
        lia
    case hend =>
      intro ra' a' s' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14' h15' hkept
      repeat (first
        | exact Runs.done (Or.inl (cv_end hg (Or.inl hends.2) hm'))
        | replace hm' := any_absorb hm')
    case hret =>
      intro s' _
      refine ConLecheX86.F2.Prove.F9.Uc.Top.wpS_open1 (fun r hφ => ?_)
      obtain ⟨b1, vis1, us1⟩ := r
      obtain ⟨hres, hrax, har1, hfw1⟩ := hφ
      have hrax' : s'.regs.rax.toBitVec = (if b1 then 1#64 else 0#64) := hrax
      have har1' : ConLecheX86.Prove.Store.ArenaOK2 { x.st with res := vis1 } us1 := har1
      have hfw1' : ConLecheX86.F2.Prove.Kept.Fresh.FreshW x.st x.img.us us1 := hfw1
      clear har1 hfw1 hrax
      simp only [ConLecheX86.F2.Prove.Kept.Fresh.rwCells, rwArgsC, callEntry, afterCall, Reg64s.get64,
        Reg64s.set64]
      cases b1
      ·
        obtain ⟨v0, hv⟩ := hres
        have hmark := resMarkH_of_crGo (st := x.st) (lN := natLitH x.st x.V x.V.wk) (lS := litFlagsH x.st x.V x.V.wk)
          (h := x.h) hv0 hv
        clear hv
        have hra : s'.regs.rax.toBitVec = 0#64 := hrax'
        xrun hk stops ["unres_class"]
        · exfalso
          have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
          rw [hra] at hz
          exact absurd hz (by decide)
        · refine X86WP.Loop.exit_runs (fun m hm => ?_)
          have hm1 : m ⊨ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
              TopCells (cxM x vis1 us1) x.gen x.aws x.f (s.regs.rsp.toBitVec - 16#64) ∗
              ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
              R := by
            simp only [cxM, TopCells, F2.Prove.F9.Cr.TopCells, StoreCells2, EnvCells, LitCell]
            rw [← h14s, ← h15s]
            xsep hm
          have hm' := SepProp.Satisfies.mono (ret_mem (x := cxM x vis1 us1) (ra := ra.toBitVec)
            (r := s.regs.rsp.toBitVec) (by show x.lo.toNat + 16 ≤ _; lia)) hm1
          refine hU.use (x := cxM x vis1 us1) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
          · exact ⟨hal, rfl, Std.ExtHashMap.sep_mono (fun _ h => h)
              (fun _ h => X86WP.Heap.sat_split_region (by lia) h)
              (X86WP.Heap.sat_split_retCell hm')⟩
          ·
            have hh32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnode).2
            refine args_fresh (t := _) ⟨h14, h15, ?_, hok, hrep, ⟨vnode, hnode⟩, hhn, hhw, hhs, hsl, hlen,
              hstamps, hlim, hroom, hA, hf⟩ har1' hfw1'
            show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia),
              Nat.mod_eq_of_lt (by rw [hdi]; lia), hdi]
          · exact ⟨acc_fresh (x := x) hfw1'.1 hsa, hea, hhsR, h56, h532, h928, hAw, harea⟩
          · exact hstk
          · rintro st (⟨-, -, -, hres⟩ | ⟨⟨hg, hcl⟩, hman⟩)
            · exact hres.elim
            · exact Runs.done (Or.inl (cv_end (ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14' h15' hkept)
                (class_false_mark hmark hcl) hman))
      ·
        have hmark := resMarkH_of_crGo (st := x.st) (lN := natLitH x.st x.V x.V.wk) (lS := litFlagsH x.st x.V x.V.wk)
          (h := x.h) hv0 hres
        clear hres
        have hra : s'.regs.rax.toBitVec = 1#64 := hrax'
        xrun hk stops ["unres_class"]
        · xend
          refine cv_ret (st' := { x.st with res := vis1 }) (img' := { x.img with us := us1 })
            (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
            ⟨hmark, ConLecheX86.F2.Prove.Kept.Fresh.StoreImgOK2_res hok vis1 us1 har1' hfw1', ⟨rfl, hfw1'⟩, hlen,
              hstamps, Nat.le_refl _⟩ ?_
          rw [← hsp]
          refine SepProp.Satisfies.mono (ret_mem (x := cxM x vis1 us1) (gen' := x.gen) (aws' := x.aws) (f' := x.f)
            (v := s.regs.rbx.toBitVec) (ra := ra.toBitVec) (r := s.regs.rsp.toBitVec)
            (by show x.lo.toNat + 16 ≤ _; lia)) ?_
          simp only [cxM, TopCells, F2.Prove.F9.Cr.TopCells, StoreCells2, EnvCells, LitCell]
          rw [← h14s, ← h15s]
          xsep hm
        · exfalso
          have hz : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hra] at hz
          exact absurd hz (by decide)
  ·
    rename_i hz
    have hv0 : x.V.ovl ≠ [] := fun h => by
      rw [(ConLecheX86.F2.Prove.F5c.Lift.Facts.ovl_iff hrep).mpr h] at hz
      exact absurd hz (by decide)
    xcallHe hC with x (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F9.Uc.CrForm.crTopXE, F2.Prove.F9.Cr.crTopX, crTopC, F2.Prove.F9.Cr.crTopC,
        TopCells, F2.Prove.F9.Cr.TopCells, EnvCells, StoreCells2, LitCell, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64,
        memRegion_zero, SepProp.emp_sepConj]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show (s.regs.rsp.toBitVec - 8#64).toNat - 8 - x.lo.toNat
          = (s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat by rw [e8, e16]; lia, ← h14s, ← h15s]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [e8]; lia
    case hdf => first | exact hdf | simpa using hdf
    case hargs =>
      refine ⟨?_, ?_, ?_, hok, hrep, ⟨vnode, hnode⟩, hhn, hhw, hlen, hstamps, hlim, ?_, hA, hf, hrb⟩
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
      · simp only [callEntry, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), e16]
        lia
    case hacc =>
      refine ⟨hsa, hea, hhsR, h56, h532, h928, hAw, ?_⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    case hstk =>
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;>
      · simp only [Reg64s.get64]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          BitVec.sub_self, BitVec.toNat_zero]
        lia
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (cv_end
        (ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14' h15' hkept) (Or.inl hends.2)
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s' hres
      obtain ⟨b, hb, hrax⟩ := hres
      refine wpS_open3 ?_
      intro gen' aws' f' hφ
      obtain ⟨hl', hs', hf'⟩ := hφ
      cases b
      ·
        have hra : s'.regs.rax.toBitVec = 0#64 := hrax
        xrun hk stops ["unres_class"]
        · exfalso
          have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
          rw [hra] at hz
          exact absurd hz (by decide)
        · refine X86WP.Loop.exit_runs (fun m hm => ?_)
          have hm' := SepProp.Satisfies.mono (ret_mem (x := x) (ra := ra.toBitVec)
            (r := s.regs.rsp.toBitVec) (by lia)) hm
          refine hU.use (x := ({ x with gen := gen', aws := aws', f := f' } : CArgs))
            (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
          · exact ⟨hal, rfl, Std.ExtHashMap.sep_mono (fun _ h => h)
              (fun _ h => X86WP.Heap.sat_split_region (by lia) h)
              (X86WP.Heap.sat_split_retCell hm')⟩
          · refine ⟨h14, h15, ?_, hok, hrep, ⟨vnode, hnode⟩, hhn, hhw, hhs, hsl, hl', hs', hlim, hroom, hA,
              show f' < 2 ^ 64 by lia⟩
            have hh32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnode).2
            show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia),
              Nat.mod_eq_of_lt (by rw [hdi]; lia), hdi]
          · exact ⟨hsa, hea, hhsR, h56, h532, h928, hAw, harea⟩
          · exact hstk
          · rintro st (⟨-, -, -, hres⟩ | ⟨⟨hg, hcl⟩, hman⟩)
            · exact hres.elim
            · refine Runs.done (Or.inl (cv_end (ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14' h15' hkept) ?_
                hman))
              rw [cvExitM_ovl hv0]
              exact class_false hb hcl
      ·
        have hra : s'.regs.rax.toBitVec = 1#64 := hrax
        xrun hk stops ["unres_class"]
        · xend
          have hmk : resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some (true, x.st) := by
            rw [resMarkH_ovl hv0, hb]; rfl
          refine cv_ret (st' := x.st) (img' := x.img)
            (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
            ⟨hmk, hok, ⟨rfl, ⟨rfl, fun _ => Or.inl rfl⟩⟩, hl', hs', hf'⟩ ?_
          rw [← hsp]
          exact SepProp.Satisfies.mono (ret_mem (x := x) (ra := ra.toBitVec)
            (r := s.regs.rsp.toBitVec) (by lia)) hm
        · exfalso
          have hz : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hra] at hz
          exact absurd hz (by decide)

/-! ## The function -/

set_option maxRecDepth 8192 in
/-- **`cv_resolve` meets `cvCR`**, relative to `consts_resolve` and `res_mark` (in their X forms) and
`unres_class`. -/
theorem cv_resolve_meetsR {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hC : ConLecheX86.F2.Prove.F9.Uc.CrForm.crTopXE.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hW : ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark"))
    (hU : ucTopC.Meets 0 (Kraken.Labels.label! "unres_class")) :
    cvCR.Meets 0 (Kraken.Labels.label! "cv_resolve") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hC hW hU x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F9.Uc.CvR
