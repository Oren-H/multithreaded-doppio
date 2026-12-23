import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPopRet
import X86WP.Heap.Lend
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockLoops
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
open ConLecheX86.Prove.F11.Drv.CheckBlockCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- The chunks of an appended list are the two lists' chunks, side by side. -/
theorem ROCells_append : ∀ R1 R2 : RO, ROCells (R1 ++ R2) = ROCells R1 ∗ ROCells R2
  | [], R2 => by simp only [List.nil_append, ROCells, emp_sepConj]
  | c :: R1, R2 => by
      simp only [List.cons_append, ROCells, ROCells_append R1 R2, sepConj_assoc]

theorem roomBytes_join (x y z : BitVec 64) (hxy : x.toNat ≤ y.toNat) (hyz : y.toNat ≤ z.toNat) :
    RoomBytes x (y.toNat - x.toNat) ∗ RoomBytes y (z.toNat - y.toNat) ⊢
      RoomBytes x (z.toNat - x.toNat) := by
  have hz := z.isLt
  have hsum : (y.toNat - x.toNat) + (z.toNat - y.toNat) = z.toNat - x.toNat := by omega
  have haddr : x + BitVec.ofNat 64 (y.toNat - x.toNat) = y := by bv_omega
  rw [← hsum, roomBytes_split x _ _ (by omega), haddr]
  exact entails_refl _

/-- **A table that is `TabLive` stays `TabLive` as the store grows**: its constructor is still a NAME node
(`IsNameN.ext`) and its field bodies still decode (`isSome_decodeE_of_ext`). -/
theorem tabLive_ext {st st' : Store} {tb : ProjTableH} (hx : st.Ext st') (h : Blk.TabLive st tb) :
    Blk.TabLive st' tb :=
  ⟨IsNameN.ext hx h.1, fun b hb => isSome_decodeE_of_ext hx (h.2 b hb)⟩

/-- **The carry of `cbIC.res` over the tail call**: the tables stay `TabLive` in the
store the tail leaves. The caller holds the fact at the `ib_block_tables` return; `r_pop_ret`'s return reads
it at `σ5`. -/
theorem tail_tabLive {Q : List ProjTableH} {σ4 σ5 : RState} (hx : σ4.store.Ext σ5.store)
    (h : ∀ tb ∈ Q, Blk.TabLive σ4.store tb) : ∀ tb ∈ Q, Blk.TabLive σ5.store tb :=
  fun tb htb => tabLive_ext hx (h tb htb)

/-- **The middle piece's junk taken out**: `P4` is `P4'` with junk; the tiling of `A ∗ P4' ∗ S` carries it. -/
theorem junk_out {A P4 P4' S B : SepProp} (h4 : P4 ⊢ P4' ∗ anyHeap) (ht : A ∗ P4' ∗ S ⊢ B) :
    A ∗ P4 ∗ S ⊢ B ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right (sepConj_mono_left h4)) ?_
  refine entails_trans (Entails.of_eq (show (A ∗ (P4' ∗ anyHeap) ∗ S) = ((A ∗ P4' ∗ S) ∗ anyHeap) by ac_rfl)) ?_
  exact sepConj_mono_left ht

section DoneTail

/-- **Junk dropped at the WP level**: the memory satisfies `J ∗ P`, so it satisfies `P`. -/
theorem wpS_drop_l [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {J P : SepProp} (h : wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (J ∗ P)) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.drop_left hm) h

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

/-- The memory at the `ib_check_block_tail` call: the seven frame words (the PASS pointer's local at `rsp+16`,
whose byte the rest of the function never reads, so it is already named as plain bytes; the tables pointer at
`rsp+8`, the overlay count at `rsp`), the knot, the room, the chunks the tail reads, the PASS record, the
tables, the spent pieces `S1` and `S2`, the stack area below, and `R` last. -/
def TailCells (a : IArgs (tierE W K I hI hN) CbA) (R S1 S2 : SepProp) (ra : Int64) (t : MachineData)
    (rsp n0 pp qa q1 q2 rt2 rt3 rt4 : BitVec 64) (R1 : RO) (q : BlockPass) (Q : List ProjTableH)
    (x4 : KImg (tierE W K I hI hN).V) (φ4 : Nat) (PR : PassViewB) : SepProp :=
  ((rsp + 56#64) ↦₆₄ ra.toBitVec) ∗ ((rsp + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((rsp + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((rsp + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((rsp + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (rsp + 16#64) 8 ∗ ((rsp + 8#64) ↦₆₄ qa) ∗
    (rsp ↦₆₄ n0) ∗
    KCells (tierE W K I hI hN).V a.S a.B x4 ∗ KnotWords a.S a.lim φ4 false ∗ IbRoom a.S a.rb rt4 a.rl ∗
    ROCells (R1 ++ a.a.R) ∗ a.a.b.cells ∗
    PR (R1 ++ a.a.R) a.a.b a.a.block pp q rt2 rt3 ∗ QV a.a.pa a.a.p qa Q q1 q2 ∗
    S1 ∗ S2 ∗ memRegion a.lo (rsp.toNat - a.lo.toNat) ∗ R

structure TailOK (a : IArgs (tierE W K I hI hN) CbA) (rsp qa q1 q2 rt4 : BitVec 64) (R1 : RO) (q : BlockPass)
    (Q : List ProjTableH) (x4 : KImg (tierE W K I hI hN).V) (φ4 : Nat) (σ4 : RState) (PL : PassLive)
    (t : MachineData) : Prop where
  tsp : t.regs.rsp.toBitVec.toNat = rsp.toNat + 56
  al : rsp.toNat % 16 = 0
  sr : RdOK rsp 64
  sw : WrOK rsp 64
  area : StackArea a.lo (rsp - 8#64)
  lim : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  lo : a.lo.toNat + 8 + nd ≤ rsp.toNat
  fuel : a.φ ≤ fuelTop
  rep : KRep (tierE W K I hI hN).V q.env1 x4 σ4
  kacc : KAcc (tierE W K I hI hN).V a.S a.B x4
  geom : IGeom (tierE W K I hI hN) a.x x4
  ext : a.σ.store.Ext σ4.store
  phi : φ4 ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ4.store a.x.img x4.img
  room : IbRoomOK a.rb rt4 a.rl
  racc : IbRoomAcc a.S rt4 a.rl
  rr : a.rt.toNat ≤ rt4.toNat
  qlo : a.rt.toNat ≤ q1.toNat
  q12 : q1.toNat ≤ q2.toNat
  qhi : q2.toNat ≤ rt4.toNat
  roacc : ROAcc (R1 ++ a.a.R)
  bacc : a.a.b.acc
  bk : BK a.a.R a.a.b a.a.pa a.a.p a.a.block
  liveq : G2.ShapeLive σ4.store q.p
  pl : PL σ4.store q
  livep : G2.ShapeLive σ4.store a.a.p
  liveQ : ∀ tb ∈ Q, ∀ e ∈ tb.bodies.toList, LiveE σ4.store e
  btop : a.a.b.top ≤ a.a.b.bw.length
  bnw : a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64
  tabLive : ∀ tb ∈ Q, Blk.TabLive σ4.store tb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_done_tailF {k : Nat} (hk : XInfixAt code k) (nl no : Nat)
    (hnl : 48 + nl ≤ nd) (hno : no ≤ nd)
    (PRf : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive)
    (htl : (tailEC W K I hI hN PRf PL QV BK nl).Meets 0 (Kraken.Labels.label! "ib_check_block_tail"))
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (tierE W K I hI hN) no).Meets 0 (Kraken.Labels.label! "ovl_pop_to"))
    (a : IArgs (tierE W K I hI hN) CbA) (R S1 S2 : SepProp) (ra : Int64) (t u : MachineData)
    (rsp n0 pp qa q1 q2 rt2 rt3 rt4 : BitVec 64) (R1 : RO) (q : BlockPass) (Q : List ProjTableH)
    (x4 : KImg (tierE W K I hI hN).V) (φ4 : Nat) (σ4 : RState)
    (st0 : Store) (hst0 : st0.Ext σ4.store)
    (hok : TailOK W K I hI hN BK nd a rsp qa q1 q2 rt4 R1 q Q x4 φ4 σ4 PL t)
    (hpacc : RdOK rt2 (rt3.toNat - rt2.toNat))
    (hS1 : ROCells R1 ∗ PRf x4.env st0 (R1 ++ a.a.R) a.a.b a.a.block pp q rt2 rt3 ∗ S1 ⊢
      RoomBytes a.rt (q1.toNat - a.rt.toNat) ∗ anyHeap)
    (hS2 : S2 ⊢ RoomBytes q2 (rt4.toNat - q2.toNat))
    (hrsp : u.regs.rsp.toBitVec = rsp) (hrdi : u.regs.rdi.toBitVec = pp)
    (hrsi : u.regs.rsi.toBitVec = qa)
    (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15)
    (hS : t.regs.r14.toBitVec = a.S) (hB : t.regs.r15.toBitVec = a.B)
    (hdf : u.df = false) (hkept : Kept t u)
    (hrun : ∀ (fe5 : EnvV) (σ5 : RState) (x5 : KImg (tierE W K I hI hN).V),
      @checkBlockTailF2 RState I a.a.mode a.a.block q Q σ4 = .ok (fe5, σ5) →
      KRep (tierE W K I hI hN).V fe5 x5 σ5 → σ4.store.Ext σ5.store →
      (∃ σ6 : RState,
          (@bumpLGenN RState I (if a.fe.ovl.length < fe5.ovl.length then 1 else 0)) σ5 = .ok ((), σ6) ∧
          @checkBlockQ RState I a.a.mode a.fe a.a.block a.a.p a.σ = .ok (Q, σ6)) ∧
        fe5.popOvlTo n0.toNat = a.fe ∧ G2.LookupOK σ5.store (fe5.popOvlTo n0.toNat))
    (Qj : MachineData → Prop) (E : Int64 → MachineData → Prop)
    (hE : ∀ (st : MachineData) (pc : Int64),
      (cbIC W K I hI hN QV BK FA PS nd).Outcome 0 a R ra t ⟨st, pc⟩ → E pc st)
    (P : SepProp)
    (hP : P ⊢ TailCells W K I hI hN QV a R S1 S2 ra t rsp n0 pp qa q1 q2 rt2 rt3 rt4 R1 q Q x4 φ4 (PRf x4.env st0)) :
    wpS (⸨prog|
      call ib_check_block_tail
      movq (%rsp), %rdi
      call ovl_pop_to
      movq 8(%rsp), %rax
      addq $24, %rsp
      popq %r13
      popq %r12
      popq %rbp
      popq %rbx
      ret⸩) Qj E u (SepProp.Satisfies P) := by
  obtain ⟨htsp, hal, hsr, hsw, harea, hlim, hlo, hfuel, hrep, hkacc, hgeom, hext, hphi, hext_pk, hroom, hracc, hrr,
    hqlo, hq12, hqhi, hroacc, hbacc, hbk, hliveq, hpl, hlivep, hliveQ, hbtop, hbnw, htabl⟩ := hok
  subst hrsp
  refine wpS_ent' hP ?_
  delta TailCells
  refine F2.Prove.F11.wpS_callIE _ (F := ?FT) (by xtgt) htl
    (⟨a.S, a.B, q.env1, x4, σ4, φ4, a.lo, a.lim, a.rb, rt4, a.rl,
    ⟨a.a.mode, a.a.block, R1 ++ a.a.R, a.a.R, a.a.b, a.a.pa, a.a.p, pp, q, rt2, rt3, qa, Q, q1, q2, x4.env,
      st0⟩⟩ :
    IArgs (tierE W K I hI hN) TailA) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc
    ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => exact ⟨rfl, hst0⟩
  case hmem =>
    simp only [IAt]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    exact ⟨hrdi, hrsi, ⟨R1, rfl⟩, hbk, hliveq, hpl, hlivep, hliveQ, hbtop, hbnw⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hphi hfuel
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (48 + nl) + 8 ≤ u.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hkacc
  case hracc => exact hracc
  case hxacc => exact ⟨hroacc, hbacc, hpacc⟩
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact hE _ _ (cb_end_of W K I hI hN QV BK FA PS nd hg' h14 h15 hkept (by cbdrop hm'))
  case hret =>
    intro s5 fe5 σ5 x5 φ5 rt5 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrr5 hroom5 _
    dsimp only at hM5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrr5 hroom5
    obtain ⟨⟨σ6, hb6, hQrun⟩, hQview, hlook⟩ := hrun fe5 σ5 x5 hM5 hrep5 hext5
    delta IAt
    dsimp only
    refine wpS_ent' ?hP (wpS_drop_l (J := anyHeap)
      (r_pop_ret W K I hI hN QV BK FA PS nd hk no hno hpop a R ra t _ _ n0 qa q1 q2 rt5 Q x5 φ5 σ5 fe5
        ?hpok rfl ?h14' ?h15' hS hB ?hdf' ?hkept' ⟨σ6, hb6, hQrun⟩ (tail_tabLive hext5 htabl) hQview Qj E hE _
        (Entails.refl _)))
    case h14' => first | rfl | exact h14
    case h15' => first | rfl | exact h15
    case hdf' => first | rfl | exact hdf
    case hkept' => first | exact hkept | rfl
    case hpok =>
      dsimp only [afterCall]
      refine ⟨?_, hal, hsr, hsw, harea, hlim, hlo, hfuel, hrep5, hka5, ?_, hext.trans hext5,
        Nat.le_trans hφ5 hphi, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext5 hext_pk hext5_pk,
        hroom5, ?_, Nat.le_trans hrr hrr5, hqlo, hq12,
        Nat.le_trans hqhi hrr5, hlook⟩
      · first
        | exact htsp
        | (show t.regs.rsp.toBitVec.toNat = u.regs.rsp.toBitVec.toNat + 56; exact htsp)
        | simpa using htsp
        | trace_state
      · first
        | exact ConLecheX86.F2.Prove.F11.IGeom.trans (tierE W K I hI hN) hgeom hgeo5
        | exact ConLecheX86.F2.Prove.F11.IGeom.trans hgeom hgeo5
        | exact hgeom.trans hgeo5
        | trace_state
      · first
        | exact hracc.mono hrr5 hroom5.le2
        | exact IbRoomAcc.mono hracc hrr5 hroom5.le2
        | trace_state
    case hP =>
      dsimp only [afterCall]
      delta PopCells
      rw [ROCells_append]
      have hup : S2 ∗ memRegion rt4 (rt5.toNat - rt4.toNat) ⊢ RoomBytes q2 (rt5.toNat - q2.toNat) :=
        entails_trans (sepConj_mono hS2 (memRegion_entails_roomBytes _ _))
          (roomBytes_join q2 rt4 rt5 hqhi hrr5)
      first
      | (refine entails_trans (Q := (ROCells R1 ∗ PRf x4.env st0 (R1 ++ a.a.R) a.a.b a.a.block pp q rt2 rt3 ∗ S1) ∗
            (S2 ∗ memRegion rt4 (rt5.toNat - rt4.toNat)) ∗
            (KCells (tierE W K I hI hN).V a.S a.B x5 ∗ KnotWords a.S a.lim φ5 false ∗
              IbRoom a.S a.rb rt5 a.rl ∗ ROCells a.a.R ∗ a.a.b.cells ∗
              QV a.a.pa a.a.p qa Q q1 q2 ∗
              memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
              ((u.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
              ((u.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((u.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
              ((u.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
              memRegion (u.regs.rsp.toBitVec + 16#64) 8 ∗
              ((u.regs.rsp.toBitVec + 8#64) ↦₆₄ qa) ∗ (u.regs.rsp.toBitVec ↦₆₄ n0) ∗ R))
          (Entails.of_eq (by ac_rfl)) ?_
         refine entails_trans (sepConj_mono hS1 (sepConj_mono hup (entails_refl _))) ?_
         exact Entails.of_eq (by ac_rfl))
      | trace_state

end DoneTail

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock
