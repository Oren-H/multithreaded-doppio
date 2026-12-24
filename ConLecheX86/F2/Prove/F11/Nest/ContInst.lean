-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Nest.LendDrop
import ConLecheX86.F2.Prove.F11.Nest.ContInstCall
import ConLecheX86.Prove.F11.Nest.FrameForms
import ConLecheX86.F2.Prove.F11.Nest.ContREntry
import ConLecheX86.F2.Prove.F11.Nest.CycleWarg
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

section Model

variable (T : TierI)

noncomputable def instK (x : IArgs T NCA) (nPc : Nat) : RM (NestFieldKind × NestState) := do
  let (nI, cty) ← @nestInstTypeF2 RState T.I x.a.mode x.fe x.a.ctx (hpOf T x) ⟨x.a.n, x.a.us, x.a.args.take nPc⟩
  if x.a.args.length != nPc + nI then
    @ConLecheX86.Model.Ind.fail RState _
      (.invalid "nested positivity: type expected (a container instance that is not fully applied)")
  else
    @nestContKeyF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.n x.a.us (x.a.args.take nPc) nPc
      cty x.a.ns

/-- `instK` from the two callees' answers and a passed fullness test. -/
theorem instK_ok (x : IArgs T NCA) (nPc : Nat) {σ σ1 σ' : RState} {nI : Nat} {cty : Handle}
    {v : NestFieldKind × NestState}
    (hit : @nestInstTypeF2 RState T.I x.a.mode x.fe x.a.ctx (hpOf T x) ⟨x.a.n, x.a.us, x.a.args.take nPc⟩ σ =
      .ok ((nI, cty), σ1))
    (hfull : x.a.args.length = nPc + nI)
    (hck : @nestContKeyF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.n x.a.us
      (x.a.args.take nPc) nPc cty x.a.ns σ1 = .ok (v, σ')) :
    instK T x nPc σ = .ok (v, σ') := by
  unfold instK
  rw [RM.bind_ok hit]
  simp only [hfull, bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact hck

theorem nestCont_eq_instK (x : IArgs T NCA) {nPc : Nat} {cs : List (CValH × Nat)} {σA σB σC σD : RState}
    {q : Handle}
    (hc : @nestContainer RState T.I x.fe x.a.n x.σ = .ok (some (nPc, cs), σA))
    (hlen : nPc ≤ x.a.args.length)
    (hidx : (x.a.args.drop nPc).anyM (occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x)) σA = .ok (false, σB))
    (hq : @pinQuotF2 RState T.I σB = .ok (q, σC)) (hnq : (x.a.n == q) = false)
    (hpc : (x.a.args.take nPc).allM (pcStep T (hpOf T x)) σC = .ok (true, σD)) :
    @nestContF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.n x.a.us x.a.args x.a.ns x.σ =
      instK T x nPc σD := by
  have hlt : ¬ (x.a.args.length < nPc) := by lia
  have hidx' : (x.a.args.drop nPc).anyM
      (fun y => @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (x.a.ctx.hiAt x.a.prog.length) y) σA =
      .ok (false, σB) := hidx
  have hpc' := hpc
  unfold pcStep hpOf at hpc'
  rw [@nestContF2.eq_def RState T.I, RM.bind_ok hc]
  dsimp only
  rw [if_neg hlt, RM.bind_ok hidx']
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok hq]
  simp only [hnq, Bool.false_eq_true, ite_false]
  rw [RM.bind_ok hpc']
  rfl

end Model

/-! ## The region, with the fact `hp < 2 ^ 64` the contract does not give yet -/

section Region

variable (T : TierI) [XHost]

omit [XHost] in
private theorem lsLenExt {st st' : ConLecheX86.Model.Store} (hx : st.Ext st') {h : Handle}
    (hs : (st.lsLen? h).isSome) : (st'.lsLen? h).isSome := by
  unfold ConLecheX86.Model.Store.lsLen? at hs ⊢
  cases hv : st.viewLs? h with
  | none => rw [hv] at hs; simp at hs
  | some v => rw [hx.viewLs? hv]; rfl

omit [XHost] in
private theorem igeom_trans' {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

omit [XHost] in
private theorem ent_via {X A A' Y Z : SepProp} (h : A ⊢ A') (h1 : X ⊢ A ∗ Y) (h2 : A' ∗ Y ⊢ Z) : X ⊢ Z :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h) h2)

private theorem racc_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- The opened arguments' record, with its facts, is `ArgsOwn` again. -/
private theorem argsOpen_own (x : IArgs T NCA) {A : BitVec 64} (h : ArgsFix T x A) :
    ArgsOpen T x A ⊢ ArgsOwn x.a.D A x.a.args :=
  pure_intro h

/-- The nine slot words are the frame's 72 slot bytes. -/
private theorem slots9 (b v0 v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64) :
    ((b ↦₆₄ v0) ∗ ((b + 8#64) ↦₆₄ v1) ∗ ((b + 16#64) ↦₆₄ v2) ∗ ((b + 24#64) ↦₆₄ v3) ∗ ((b + 32#64) ↦₆₄ v4) ∗
      ((b + 40#64) ↦₆₄ v5) ∗ ((b + 48#64) ↦₆₄ v6) ∗ ((b + 56#64) ↦₆₄ v7) ∗ ((b + 64#64) ↦₆₄ v8)) ⊢
      memRegion b 72 := by
  rw [region72]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (pointsTo64_memRegion _ _))))))))

set_option maxHeartbeats 8000000 in
/-- **`ib_nest_cont__inst`, given `hp < 2 ^ 64`** (gap K3, now the last conjunct of `ncSig.regs`; `r_inst'` takes it
from `Fix.regs`): the text hands `ib_nest_inst_type` the slot word `hp mod 2 ^ 64`, the model `hp`. Against the cut
table with K1 and K2 (`QOK`, the folds from `g.σi`, `Fix.w`). -/
theorem r_inst_core {k : Nat} (hk : XInfixAt contCode k) (nd ndi ndk f : Nat)
    (hnd : 112 + ndi ≤ nd) (hnd' : 112 + ndk ≤ nd)
    (hit : ∀ mode, (instTypeKC T mode ndi).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (nckCf T ndk f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (K : BitVec 64)
    (hhp : hpOf T x < 2 ^ 64) (hfuel : x.a.fuel ≤ f) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.inst g K) := by
  have hitl := instTypeLent_meets T (hit x.a.mode)
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, ⟨hK1, hK2⟩, h13, hok, ⟨hpc, hidx, q, hq, hnq⟩, hfix⟩ := hpre
  have hw := hfix.w
  have hrun0 := nestCont_eq_instK T x hok.cont hok.len hidx hq hnq hpc
  have hstk : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hfix.need
  have hlen : (x.a.args.take g.nPc).length = g.nPc := by
    rw [List.length_take, Nat.min_eq_left hok.len]
  have hds32 : ∀ y ∈ x.a.args.take g.nPc, y < 2 ^ 32 := fun y hy => hok.args.2.1 y (List.mem_of_mem_take hy)
  have hdslive : ∀ y ∈ x.a.args.take g.nPc, LiveE g.σi.store y := fun y hy => hok.live y (List.mem_of_mem_take hy)
  have hrl := x.rl.isLt
  have hr8 : 24 + 4 * g.nPc ≤ round8 (24 + 4 * g.nPc) := by unfold round8; lia
  have hle2 := hok.room.le2
  have hrdK : RdOK K 24 := by
    refine RdOK.of_wr (hfix.racc.2.2.2.within ?_)
    rw [BitVec.toNat_sub_of_le (by lia)]; lia
  have hK24 : (K + 24#64).toNat = K.toNat + 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have hrdK2 : RdOK (K + 24#64) (4 * g.nPc) := by
    refine RdOK.of_wr (hfix.racc.2.2.2.within ?_)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hK24]; lia), hK24]; lia
  have hko : ((K ↦₆₄* [ConLecheX86.Prove.Store.pack x.a.n x.a.us, K + 24#64,
        ConLecheX86.Prove.Store.pack g.nPc g.nPc]) ∗
      X86WP.Heap.pointsToWords32 (K + 24#64) ((x.a.args.take g.nPc).map (BitVec.ofNat 32))) ⊢
      KeyW K ⟨x.a.n, x.a.us, x.a.args.take g.nPc⟩ g.nPc :=
    pure_intro ⟨hok.n32, hok.us32, hok.nPc32, hlen, hds32, hrdK, hrdK2⟩
  have htrl := t.regs.rsp.toBitVec.isLt
  have h104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hguard : StackAt 112 t.regs.rsp.toBitVec := hfix.area.guard (slack := 112) (by lia)
  have hrdo : ∀ o : Nat, o ≤ 104 → RdOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 o) 8 := by
    intro o ho
    refine hguard.1.within ?_
    rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 o - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) =
      BitVec.ofNat 64 (o + 8) by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_ofNat]; lia
  have hwro : ∀ o : Nat, o ≤ 104 → WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 o) 8 := by
    intro o ho
    refine hguard.2.within ?_
    rw [show s.regs.rbp.toBitVec + BitVec.ofNat 64 o - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) =
      BitVec.ofNat 64 (o + 8) by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_ofNat]; lia
  have hrd0 : RdOK s.regs.rbp.toBitVec 8 := by simpa using hrdo 0 (by lia)
  have hrd8 := hrdo 8 (by lia)
  have hrd16 := hrdo 16 (by lia)
  have hrd40 := hrdo 40 (by lia)
  have hrd48 := hrdo 48 (by lia)
  have hrd56 := hrdo 56 (by lia)
  have hrd64 := hrdo 64 (by lia)
  have hwr64 := hwro 64 (by lia)
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := hfix.area.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp, h104]; have := hfix.al; lia
  have ht : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : s.regs.rbp.toBitVec + 104#64 - 40#64 = s.regs.rbp.toBitVec + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [BodyMem, Slots, Lent, Saved, KeyPart, List.take_take, Nat.min_self]
  rw [← hbp, ht, e40]
  xnormt
  xrun hk
  refine wpS_callIL T (F := ?F1) (by xtgt) hitl
    (⟨x.S, x.B, x.fe, g.xi, g.σi, g.φi, x.lo, x.lim, x.rb, g.rti, x.rl,
      ⟨x.a.C, x.a.ctx, x.a.nh, hpOf T x, K, ⟨x.a.n, x.a.us, x.a.args.take g.nPc⟩, true, g.nPc⟩⟩ : IArgs T IT)
    rfl ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    refine ent_via hko (by xent) ?_
    delta IAt
    dsimp only
    rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm]
    xent
  case h14 => rw [h14]; exact hfix.S
  case h15 => rw [h15]; exact hfix.B
  case hregs =>
    have hname : IsNameN g.σi.store x.a.n := by
      obtain ⟨-, -, -, -, -, -, hhdv, -, -, -, -, -⟩ := hfix.regs
      exact IsNameN.ext hok.ext (isNameN_of_const hfix.rep.1.wf hhdv)
    have hsort : Leaf.LiveL g.σi.store x.a.ctx.sort := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hs, -⟩ := hfix.regs
      exact Leaf.LiveL.ext hok.ext hs
    refine ⟨?_, ?_, ?_, ?_, hname, lsLenExt hok.ext (lsLen_of_regs T hfix.regs), hdslive, hsort⟩
    · simp only [callEntry, Reg64s.get64, Reg64s.set64] at *
      first | exact hbx | simp_all
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhp]
    · exact hhp
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact h13
  case hrep => exact hok.rep
  case htop => exact Nat.le_trans hok.φle hfix.top
  case hlo => exact hfix.slack
  case hneed => show x.lo.toNat + ndi + 8 ≤ _; rw [hsp, h104]; lia
  case hroom => exact hok.room
  case hacc => exact hok.acc
  case hracc => exact racc_mono hfix.racc hok.rtle hok.room.le2
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    have hg'' : GiveUpAt (callEntry s ra').noMem a' s' := hg'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg'' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact end_any hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    obtain ⟨nI, cty⟩ := v
    obtain ⟨hrax, hnI62, hrdx, hlive1⟩ := id hres1
    delta IAt
    dsimp only [itSig]
    rw [keyIn_true]
    have hrax' : s1.regs.rax.toBitVec.toNat = nI := by
      simpa [afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] using hrax
    have hrdx' : (BitVec.setWidth 32 s1.regs.rdx.toBitVec).toNat = cty := by
      simpa [afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] using hrdx
    have hnI32' : nI < 2 ^ 62 := hnI62
    have hM1' : @nestInstTypeF2 RState T.I x.a.mode x.fe x.a.ctx (hpOf T x)
        ⟨x.a.n, x.a.us, x.a.args.take g.nPc⟩ g.σi = .ok ((nI, cty), σ1) := hM1
    have hlive1' : LiveE σ1.store cty := hlive1
    have hext1' : g.σi.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hφ1' : φ1 ≤ g.φi := hφ1
    have hrt1' : g.rti.toNat ≤ rt1.toNat := hrt1
    have hroom1' : IbRoomOK x.rb rt1 x.rl := hroom1
    have hrep1' : KRep T.V x.fe x1 σ1 := hrep1
    have hgeo1' : IGeom T g.xi x1 := hgeo1
    have hacc1' : KAcc T.V x.S x.B x1 := hacc1
    have henv1' : x1.env = g.xi.env := henv1
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩, end_any hm (by xent)⟩
    ·
      rename_i heq
      have hfull : x.a.args.length = g.nPc + nI := by
        have h1 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        have hb : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
        rw [hb] at h1
        have := hok.nPc32; have := hok.args.1; have := hrax'; have := hnI32'
        lia
      have hfuel64 : x.a.fuel < 2 ^ 64 := by
        have h := hfix.regs.2.1; rw [← h]; exact BitVec.isLt _
      have hkb : x.a.kb < 2 ^ 64 := by
        have h := hfix.regs.2.2.2.1; rw [← h]; exact BitVec.isLt _
      have hck' : (ibKWC T (nkSig ndk) (fun y => NsCells y.C y.ns)
          (fun y fe => @nestContKeyF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
            y.key.ds y.nPc y.cty y.ns)
          (fun a => nestW T (·.ns) a ∧ a.a.fuel ≤ f)).Meets 0
          (Kraken.Labels.label! "ib_nest_cont_key") := ibKWC_warg T hck
      refine wpS_callKWC T (F := ?F2) (by xtgt) hck'
        (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.lo, x.lim, x.rb, rt1, x.rl,
          ⟨x.a.mode, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, x.a.fuel, x.a.kb, K,
            ⟨x.a.n, x.a.us, x.a.args.take g.nPc⟩, g.nPc, cty, x.a.ns⟩⟩ : IArgs T NKA)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hwarg ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret
        ?hend
      case hmem =>
        delta IAt
        dsimp only [nkSig]
        rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm]
        xent
      case h14 => rw [h14]; exact hfix.S
      case h15 => rw [h15]; exact hfix.B
      case hregs =>
        have hextA : x.σ.store.Ext σ1.store := hok.ext.trans hext1'
        have hextA_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) hext1' hok.ext_pk hext1'_pk)
        have hname1 : IsNameN σ1.store x.a.n := by
          obtain ⟨-, -, -, -, -, -, hhdv, -, -, -, -, -⟩ := hfix.regs
          exact IsNameN.ext hextA (isNameN_of_const hfix.rep.1.wf hhdv)
        have hls1 : (σ1.store.lsLen? x.a.us).isSome := lsLenExt hextA (lsLen_of_regs T hfix.regs)
        have hcty32 : cty < 2 ^ 32 := by
          rw [← hrdx']
          exact (BitVec.setWidth 32 s1.regs.rdx.toBitVec).isLt
        have hfv1 : Replace.FvMapOK σ1.store (.holeImg x.a.ctx x.a.prog x.a.prog.length) := by
          obtain ⟨-, -, -, -, -, -, -, -, -, hfv, -, -⟩ := hfix.regs
          exact Replace.FvMapOK.mono hextA hfv
        have hsort1 : Leaf.LiveL σ1.store x.a.ctx.sort := by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, hs, -⟩ := hfix.regs
          exact Leaf.LiveL.ext hextA hs
        have hhi32 : x.a.ctx.hiAt x.a.prog.length < 2 ^ 64 := hhp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlive1', (fun h hh => (hdslive h hh).ext hext1'), hname1, hok.n32,
          hls1, hcty32, hhi32, hfv1, hsort1⟩
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]; exact hbx
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfuel64]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkb]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]; exact h13
        · simp only [callEntry, Reg64s.get64, Reg64s.set64]
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (BitVec.setWidth 32 s1.regs.rdx.toBitVec).isLt; lia)]
          exact hrdx'
      case hrep => exact hrep1'
      case htop => exact Nat.le_trans hφ1' (Nat.le_trans hok.φle hfix.top)
      case hlo => exact hfix.slack
      case hneed => show x.lo.toNat + ndk + 8 ≤ _; rw [hsp, h104]; lia
      case hroom => exact hroom1'
      case hwarg => exact ⟨⟨hw.1, hw.2.mono (Nat.le_trans hok.rtle hrt1')⟩, hfuel⟩
      case hacc => exact hacc1'
      case hracc => exact racc_mono hfix.racc (Nat.le_trans hok.rtle hrt1') hroom1'.le2
      case hxacc => exact hfix.nsacc
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        have hg'' : GiveUpAt (callEntry _ ra').noMem a' s' := hg'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg'' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any hm' (by xent)
      case hret =>
        intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
        have hM2' : @nestContKeyF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.n x.a.us
            (x.a.args.take g.nPc) g.nPc cty x.a.ns σ1 = .ok (v2, σ2) := hM2
        have hrep2' : KRep T.V x.fe x2 σ2 := hrep2
        have hgeo2' : IGeom T x1 x2 := hgeo2
        have hacc2' : KAcc T.V x.S x.B x2 := hacc2
        have hext2' : σ1.store.Ext σ2.store := hext2
        have hext2'_pk := hext2_pk
        have hφ2' : φ2 ≤ φ1 := hφ2
        have hrt2' : rt1.toNat ≤ rt2.toNat := hrt2
        have hroom2' : IbRoomOK x.rb rt2 x.rl := hroom2
        have hres2' : s2.regs.rax.toBitVec.toNat = nkCode v2.1 := by
          simpa [afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, nkSig] using hres2
        have hrd72 := hrdo 72 (by lia)
        have hrd80 := hrdo 80 (by lia)
        have hrd88 := hrdo 88 (by lia)
        have hrd96 := hrdo 96 (by lia)
        have hrd104 := hrdo 104 (by lia)
        delta IAt
        dsimp only [nkSig]
        xrun hk
        xend
        refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T v2 σ2 x2 φ2 rt2 ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩
          hkept ⟨?_, ?_, hrep2', igeom_trans' T (igeom_trans' T hok.geom hgeo1') hgeo2', hacc2',
            hok.ext.trans (hext1'.trans hext2'), Nat.le_trans hφ2' (Nat.le_trans hφ1' hok.φle), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) (hext1'.trans hext2') hok.ext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk)),
            Nat.le_trans hok.rtle (Nat.le_trans hrt1' hrt2'), hroom2'⟩
          (henv2.trans (henv1'.trans hok.env)) ?_
        · show s.regs.rbp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
          rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show @nestContF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.n x.a.us x.a.args x.a.ns x.σ =
            .ok (v2, σ2)
          rw [hrun0]
          exact instK_ok T x g.nPc hM1' hfull hM2'
        · exact hres2'
        · dsimp only [ncSig]
          rw [ht]
          refine Frame.ret_mem_b104 (b := s.regs.rbp.toBitVec) (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec)
            (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
            (by rw [← ht]; lia) ?_
          rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm] at hm
          rw [hok.A] at hm
          simp only [Spent] at hm
          have hKc : (K + 24#64 + BitVec.ofNat 64 (4 * g.nPc)).toNat = K.toNat + 24 + 4 * g.nPc := by
            have := g.rti.isLt
            rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
          refine SepProp.Satisfies.drop_left (P := KeyPRO K ⟨x.a.n, x.a.us, x.a.args.take g.nPc⟩ g.nPc)
            (SepProp.Satisfies.mono ?_ hm)
          refine ent_via (argsOpen_own T x (hok.A ▸ hok.args)) (by xent) ?_
          refine ent_via (cont_span4 x.a.C v2.2 (a := x.rt) (b := K)
            (c := K + 24#64 + BitVec.ofNat 64 (4 * g.nPc)) (d := g.rti) (e := rt1) (f := rt2)
            (l2 := 24 + 4 * g.nPc) (l3 := round8 (24 + 4 * g.nPc) - 24 - 4 * g.nPc)
            (l4 := rt1.toNat - g.rti.toNat) hK1 (by lia) (by lia) hrt1' hrt2' (by lia) (by lia) rfl)
            (by xent) ?_
          refine ent_via (slots9 s.regs.rbp.toBitVec (BitVec.ofNat 64 x.a.fuel) x.a.P (BitVec.ofNat 64 x.a.kb)
            (BitVec.ofNat 64 x.a.hd) x.a.A (BitVec.ofNat 64 x.a.args.length) (BitVec.ofNat 64 g.nPc)
            (BitVec.ofNat 64 (hpOf T x)) (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)))
            (by xent) ?_
          xent

/-- **`ib_nest_cont__inst`** — the statement of `Cont.r_inst`, exactly.  `hp < 2 ^ 64` is the
last conjunct of `ncSig.regs`, which the cut table keeps as
`Fix.regs`. -/
theorem r_inst' {k : Nat} (hk : XInfixAt contCode k) (nd ndi ndk f : Nat)
    (hnd : 112 + ndi ≤ nd) (hnd' : 112 + ndk ≤ nd)
    (hit : ∀ mode, (instTypeKC T mode ndi).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (nckCf T ndk f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (K : BitVec 64)
    (hfuel : x.a.fuel ≤ f) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.inst g K) := by
  intro s hpre m hmem
  obtain ⟨-, -, -, -, -, hfix⟩ := id hpre
  have hhp : hpOf T x < 2 ^ 64 := hfix.regs.2.2.2.2.2.2.2.2.1
  exact r_inst_core T hk nd ndi ndk f hnd hnd' hit hck x R ra t g K hhp hfuel s hpre m hmem

end Region

end ConLecheX86.F2.Prove.F11.Nest.Cont
