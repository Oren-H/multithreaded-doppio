import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.F2.Prove.F7.UnitLikeStructA
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt ListAt BitIs kindOf ckOf
  TableAt tableAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC)

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.UnitLikeStruct

/-- The entry block after `callq env_find`. -/
def armCode : Program := ⸨prog|
  testq %rax, %rax
  je unit_like_struct__false
  cmpb $5, 0(%rax)
  jne unit_like_struct__false
  movl 16(%rax), %ecx
  movl %edi, %r11d
  movl 12(%rax), %edi
  leaq (%rdx,%rdi,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  leaq 16(%r15,%r13,4), %rsi
  movq 8(%r15,%r13,4), %rdx
  cmpq %r8, %rdx
  jbe unit_like_struct__nok
  movq %r8, %rdx⸩

theorem armCode_eq : UnitLikeStruct.b0.drop 33 = armCode := rfl

section Arm

/-! ### Small facts -/

theorem ua_envCells_two (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ ((e.rb ↦₆₄* e.rws) ∗ (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws))) := by
  unfold EnvCells; ac_rfl

/-- The environment's cells with the area of list base `bs` in front. -/
theorem ua_env_split {S bs : BitVec 64} {e : EnvImg} {ws : List (BitVec 64)} (hbs : bs = e.eb ∨ bs = e.rb)
    (hAW : areaWs e bs = ws) : ∃ Oth : SepProp, EnvCells S e = (bs ↦₆₄* ws) ∗ Oth := by
  obtain ⟨R', hR'⟩ : ∃ R' : SepProp, EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ ((e.rb ↦₆₄* e.rws) ∗ R') :=
    ⟨_, ua_envCells_two S e⟩
  subst hAW
  by_cases h : bs = e.eb
  · subst h
    refine ⟨(e.rb ↦₆₄* e.rws) ∗ R', ?_⟩
    rw [hR', show areaWs e e.eb = e.ews by simp [areaWs]]
  · have h2 := hbs.resolve_left h
    subst h2
    refine ⟨(e.eb ↦₆₄* e.ews) ∗ R', ?_⟩
    rw [hR', show areaWs e e.rb = e.rws by simp [areaWs, h]]
    ac_rfl

/-- The kind byte compare (`cmpb $5`): equal. -/
theorem ua_sw8_eq5 {w : BitVec 64} (h : BitVec.setWidth 8 w = 5#8) : ConLecheX86.Prove.Store.fld w 0 8 = 5 := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  lia

/-- The kind byte compare (`cmpb $5`): not equal. -/
theorem ua_sw8_ne5 {w : BitVec 64} (h : (BitVec.setWidth 8 w == 5#8) = false) :
    ConLecheX86.Prove.Store.fld w 0 8 ≠ 5 := by
  intro h0
  have h1 : BitVec.setWidth 8 w = 5#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  rw [h1] at h
  exact absurd h (by decide)

/-- `u32At` is `u32W` (`IotaRecA.u32At_eq`). -/
theorem ua_u32At_eq (ws : List (BitVec 64)) (p m : Nat) : u32At ws p m = u32W ws (2 * p + m) := by
  unfold u32At u32W ConLecheX86.Prove.Store.fld
  have e1 : p + m / 2 = (2 * p + m) / 2 := by lia
  have e2 : m % 2 = (2 * p + m) % 2 := by lia
  rw [e1, e2]
  rfl

/-- A counted list at word `p` of an environment area, as a walk reads it (`IotaRecA.listAt_holds`). -/
theorem ua_listAt_holds {e : EnvImg} {base : BitVec 64} {lim p : Nat} {L : List Handle}
    (hb : base = e.eb ∨ base = e.rb) (hlim : lim ≤ (areaWs e base).length)
    (hl : ListAt (areaWs e base) lim p L) (img : StoreImg2) {n : Nat} (hn : n ≤ L.length) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n L (KLoc.env base (2 * p + 1)) := by
  obtain ⟨hw, -, hc⟩ := hl
  refine ⟨hb, ?_, fun i hi => ?_⟩
  · unfold Env.listWords at hw; lia
  · have := hc i (by lia)
    rw [ua_u32At_eq] at this
    rw [show 2 * p + 1 + i = 2 * p + (i + 1) by lia, this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by lia), Option.getD_some]

/-- The level list node `us` as a walk reads it: its units from unit `us + 4` of the arena. -/
theorem ua_holds_arena {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {usL : List Nat}
    (hls : st.viewLs? us = some usL) (htop : us + (Node.ls usL).units ≤ img.top) (e : EnvImg) {n : Nat}
    (hn : n ≤ usL.length) : ConLecheX86.F2.Prove.F7.KLoc.Holds img e n usL (KLoc.arena (us + 4)) := by
  obtain ⟨-, hlsi, -⟩ := ls_facts hok hls
  have hu : 4 + usL.length ≤ (Node.ls usL).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]; lia
  refine ⟨by lia, fun i hi => ?_⟩
  have h1 := hlsi i (by lia)
  have h2 : usL[i]'(by lia) = usL.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  exact h1.trans h2

/-- The u32 cell `2p` of the first `lim` words, `p < lim`: the count of a counted list at word `p`. -/
theorem ua_u32Of_take_lo (ws : List (BitVec 64)) {lim p : Nat} (hp : p < lim) :
    ConLecheX86.Prove.F5c.u32Of (ws.take lim) (2 * p) = u32At ws p 0 := by
  unfold ConLecheX86.Prove.F5c.u32Of u32At ConLecheX86.Prove.Store.fld
  rw [show 2 * p / 2 = p by lia, show 2 * p % 2 = 0 by lia, show p + 0 / 2 = p by lia,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp]
  rfl

/-- With no overlay entry a found constant's name, in `r`, is an installed constant's, with that constant's level names (`FrLx.nmOf`). -/
theorem ua_name {st : Store} {img : StoreImg2} {env : EnvV} {e : EnvImg} {n : Nat} {c : CInfoH} {r : BitVec 64} (hok : StoreImgOK2 st img)
    (hrep : EnvRep st env img e) (h0 : e.n = 0) (hn : IsNameN st n) (hf : env.findV st n = some c) (hr : r.toNat = n) :
    r ≠ 0#64 ∧ ConLecheX86.Hand.Kept.FrLx.nmOf env.base st r.toNat = some c.cv.lps := by
  obtain ⟨w, hw⟩ := hn
  have hp := ConLecheX86.F2.Prove.Env.name_pos_nat hok hw
  refine ⟨fun h => ?_, ?_⟩
  · rw [h] at hr; simp at hr; lia
  · have ho : env.ovl = [] := List.length_eq_zero_iff.mp (hrep.ovl_len.trans h0)
    unfold EnvV.findV at hf
    rw [ho] at hf
    simp only [List.find?_nil] at hf
    rw [hr]
    unfold ConLecheX86.Hand.Kept.FrLx.nmOf
    rw [ite_eq_left (by rw [hw]; rfl), hf]; rfl

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem arm_found {k : Nat} (hk : XInfixAt UnitLikeStruct.codeX k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (ndX : Nat) (hndX : ndX ≤ 65536)
    (hilp : (LxK.instLPXK W ndX).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t u : MachineData) (φ : Nat)
    {h S us : Handle} {usL args : List Handle} {cvS : CValH} {caps : IndCapsH} {tbl : ProjTableH} {c : CInfoH}
    (ha : Red.appFnS x.σ.store x.a.i = some h) (hv : x.σ.store.viewE? h = some (.const S us))
    (hls : x.σ.store.viewLs? us = some usL) (hf : x.fe.findV x.σ.store S = some (.indInfo cvS caps))
    (he : caps.eta = true) (hl : usL.length = cvS.lps.length) (ht : x.fe.findTableV x.σ.store S = some tbl)
    (hargs : Red.appArgsAccS x.σ.store x.a.i [] = some args) (hn : args.length = tbl.numParams)
    (hna : Red.numArgsS x.σ.store x.a.i 0 = some args.length)
    (hlive : ∀ a ∈ args, LiveE x.σ.store a) (hlw : LiveE x.σ.store x.a.i) (hk32 : args.length < 2 ^ 32)
    (hfc : x.fe.findV x.σ.store tbl.ctor = some c) (hdec : (x.σ.store.decodeE c.cv.type).isSome)
    {bs : BitVec 64} {ws : List (BitVec 64)} {lim o : Nat}
    (hbs : bs = x.x.env.eb ∨ bs = x.x.env.rb) (hAW : areaWs x.x.env bs = ws)
    (hgeo : 0 < bs.toNat ∧ bs.toNat + 8 * ws.length ≤ 2 ^ 64) (hlim : lim ≤ ws.length)
    (hrd : RdOK bs (8 * ws.length)) (hcr : CRecOK ws lim o c)
    (hpf : x.x.env.n = 0 → bs = x.x.env.eb ∧ lim = x.x.env.et)
    (hg : Geo W n f x t u)
    (hbx : u.regs.rbx.toBitVec.toNat = x.a.i) (hbp : u.regs.rbp.toBitVec.toNat = x.a.d)
    (h12 : u.regs.r12.toBitVec.toNat = args.length) (h13 : u.regs.r13.toBitVec.toNat = us)
    (hax : u.regs.rax.toBitVec = bs + BitVec.ofNat 64 (8 * o)) (hdx : u.regs.rdx.toBitVec = bs)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ) (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x) (hφ : φ ≤ x.φ)
    {sl : BitVec 64} (hsl : sl.toNat = tbl.numFields) (hnc : IsNameN x.σ.store tbl.ctor) (hdi : u.regs.rdi.toBitVec.toNat = tbl.ctor) :
    wpS (UnitLikeStruct.b0.drop 33)
      (fun s' => Runs (Host.addrOf (k + UnitLikeStruct.b0.length)) s'
        ((cuts W K n f x R ra t).Tgt ((unitLikeStructC W K n f).Outcome 0 x R ra t) (2 ^ 68)))
      (fun a s' => Runs a s' ((cuts W K n f x R ra t).Tgt ((unitLikeStructC W K n f).Outcome 0 x R ra t) (2 ^ 68)))
      u
      (SepProp.Satisfies (FrameSP ra t (t.regs.rsp.toBitVec - 40#64) sl ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φ x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))) := by
  obtain ⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlimt, harea, hlo, hφn, hφt⟩ := hg
  have hS : x.S = u.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = u.regs.r15.toBitVec := by rw [h15, hB15]
  have ho6 := hcr.1
  have hoN : o + 6 ≤ ws.length := Nat.le_trans ho6 hlim
  have hraxN : u.regs.rax.toBitVec.toNat = bs.toNat + 8 * o := by
    rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hraxK : (u.regs.rax.toBitVec - bs).toNat = 8 * o := by
    rw [hax, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
  have hrdxN : u.regs.rdx.toBitVec.toNat = bs.toNat := by rw [hdx]
  have hrdxK : (u.regs.rdx.toBitVec - bs).toNat = 0 := by rw [hdx]; simp
  obtain ⟨Oth, hOth⟩ := ua_env_split (S := x.S) hbs hAW
  have hb40 : t.regs.rsp.toBitVec = u.regs.rsp.toBitVec + 40#64 := t_of_s hsp
  have hu40 : u.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat (by unfold cStackSlack at hlo; lia)
  have harea' : StackArea x.lo (u.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = u.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hB1 : RdOK u.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [← hB]; exact hacc.1.2.1
  obtain ⟨-, -, hus32, usL', hls', husd, hustop⟩ := const_facts hrep.1.wf hrep.1.wf2 hv
  have husL : usL = usL' := by rw [hls] at hls'; exact Option.some.inj hls'
  subst husL
  obtain ⟨hlsw, -, htopl⟩ := ls_facts hrep.1 hls
  have hu4 : 4 + usL.length ≤ (Node.ls usL).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]; lia
  have hustop' : (us : Nat) + (Node.ls usL).units ≤ (x.σ.store.top : Nat) := hustop
  have hL32 : x.x.img.us.length ≤ 2 ^ 32 := hrep.1.arena.len ▸ hrep.1.wf2.cap_le
  have hb13 : u.regs.r13.toBitVec.toNat + 8 / 4 + 1 < x.x.img.us.length := by
    simp only [Handle] at *; rw [h13]; lia
  have hlw13 : u64At x.x.img.us (u.regs.r13.toBitVec.toNat + 8 / 4) = BitVec.ofNat 64 usL.length := by
    rw [h13]; exact hlsw
  have hlw13' : u64At x.x.img.us (u.regs.r13.toBitVec.toNat + 2) = BitVec.ofNat 64 usL.length := hlw13
  have hUL : (BitVec.ofNat 64 usL.length).toNat = usL.length := by
    rw [BitVec.toNat_ofNat]
    simp only [Handle] at *
    lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = u.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  rw [armCode_eq, ← hsp]
  simp only [FrameSP, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hOth]
  simp only [hS, hB]
  xstep 8
  ·
    rename_i h0
    exfalso
    have h0' := congrArg BitVec.toNat h0
    rw [hraxN] at h0'
    simp at h0'
    lia
  ·
    rename_i _ hnz hk5
    rw [hraxK, show 8 * o / 8 = o by lia] at hk5
    xrun hk
    have hk5' := ua_sw8_ne5 hk5
    have hnc : ∀ cvC a b c', x.fe.findV x.σ.store tbl.ctor ≠ some (.ctorInfo cvC a b c') := by
      intro cvC a b c' h'
      rw [hfc] at h'
      obtain rfl := Option.some.inj h'
      exact hk5' (hcr.kind.trans rfl)
    xend
    refine ent_ret W K (pointsTo64_memRegion (t.regs.rsp.toBitVec - 40#64) sl) false x.σ x.x φ (s := t) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hlimt hlo ?_ ?_ ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨struct_none (shape_noctor ha hv hls hf he hl ht hargs hn hnc), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
        hφ, fun _ _ _ => rfl⟩ hm ?_
    · show u.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb40]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · first | rfl | exact hdf
    · rw [← hsp, hb40]
      simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hOth]
      simp only [hS, hB]
      rw [show u.regs.rsp.toBitVec + 40#64 - 8#64 = u.regs.rsp.toBitVec + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show u.regs.rsp.toBitVec + 40#64 - 16#64 = u.regs.rsp.toBitVec + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show u.regs.rsp.toBitVec + 40#64 - 24#64 = u.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show u.regs.rsp.toBitVec + 40#64 - 32#64 = u.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
  all_goals (
    rename_i _ hnz hk5
    rw [hraxK, show 8 * o / 8 = o by lia] at hk5
    have hk5' := ua_sw8_eq5 hk5
    have hck : ckOf c = 5 := by rw [← hcr.kind]; exact hk5'
    obtain ⟨cvC, np, nf, ind, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_ctor.1 hck
    have e12 : (u.regs.rax.toBitVec + 12#64 - bs).toNat = 8 * o + 12 := by
      rw [hax, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      lia
    have e16 : (u.regs.rax.toBitVec + 16#64 - bs).toNat = 8 * o + 16 := by
      rw [hax, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      lia
    rw [e12, e16, show (8 * o + 12) / 8 = o + 1 by lia, show (8 * o + 12) % 8 = 4 by lia,
      show (8 * o + 16) / 8 = o + 2 by lia, show 8 * 4 = 32 from rfl]
    have hlpoN : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32))).toNat =
        ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 := fld_hi _
    have hty : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64))).toNat = cvC.type :=
      (fld_lo _).trans hcr.2.2.2.1
    have hlps : ListAt ws lim (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32) cvC.lps := hcr.2.2.1
    generalize BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64 >>> 32)) = Lv at hlpoN ⊢
    generalize hlpo : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 = lpo at hlpoN hlps
    obtain ⟨hlb, hl0, hli⟩ := hlps
    have hlw1 : lpo + 1 ≤ lim := by unfold Env.listWords at hlb; lia
    have eL : (u.regs.rdx.toBitVec + Lv * 8#64 - bs).toNat = 8 * lpo := by
      rw [hdx, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hlpoN, BitVec.toNat_ofNat]; lia
    have hLL := u32_lo ws lpo
    rw [hl0] at hLL
    refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_pair (B := u.regs.r15.toBitVec) (i := u.regs.r13.toBitVec)
      (us := x.x.img.us) 8 2 (by xent) rfl hb13) (fun _ => ?_)
    xrun hk
    all_goals try rw [eL, show 8 * lpo / 8 = lpo by lia] at *
    all_goals try rw [hlw13] at *
    all_goals try rw [hlw13'] at *
    all_goals (
      rename_i hcb
      first
      | (have hle : usL.length ≤ cvC.lps.length := by
            have h1 := hcb
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hLL, hUL] at h1
            exact h1
         generalize hdv : BitVec.ofNat 64 usL.length = dv at hUL ⊢
         have hdvM : dv.toNat = min cvC.lps.length usL.length := by rw [hUL]; lia)
      | (have hlt : cvC.lps.length < usL.length := by
            have h1 := hcb
            simp only [BitVec.ult, decide_eq_true_eq, hLL, hUL] at h1
            exact h1
         generalize hdv : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD lpo 0#64)) = dv at hLL ⊢
         have hdvM : dv.toNat = min cvC.lps.length usL.length := by rw [hLL]; lia)
      refine LxK.wpS_callLPX W (F := ?F1) (by xtgt) hilp (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ φ
        (⟨KLoc.env bs (2 * lpo + 1), KLoc.arena (us + 4), cvC.lps, usL, cvC.type⟩ : ILA)) ?hmem ?h14 ?h15 ?hregs ?hxi ?hnm ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc
        ?harea ?hal ?hdf ?hret ?hend
      case hnm =>
        intro hn0
        have h32 : (tbl.ctor : Nat) < 2 ^ 32 := by obtain ⟨w, hw⟩ := hnc; exact ConLecheX86.F2.Prove.Env.name_lt32_nat hrep.1 hw
        obtain ⟨h1, h2⟩ := ua_name (r := BitVec.setWidth 64 (BitVec.setWidth 32 u.regs.rdi.toBitVec)) hrep.1 hrep.2.2.1.1 hn0 hnc hfc (FormerSortLoop.zext32 hdi h32)
        exact Or.inr ⟨h1, cvC.lps, h2, Nat.min_le_left _ _, rfl⟩
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, LxK.sigX, ILA.xcells, KLoc.cells]
        rw [show ∀ S B e, (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B e = EnvCells S e from fun _ _ _ => rfl, hOth]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs =>
        refine ⟨?_, us, rfl, hls, hus32⟩
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        show (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hdec⟩
        · apply BitVec.eq_of_toNat_eq
          simp only [KLoc.addr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hlpoN, hrdxN]
          lia
        · apply BitVec.eq_of_toNat_eq
          simp only [KLoc.addr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]
          lia
        · exact hdvM
        · exact hty
        · exact fun w hw => husd w (List.mem_of_mem_take hw)
      case hxi =>
        have hus1 : 1 ≤ (us : Nat) := (handle_bounds hrep.1.wf (ConLecheX86.Link.node?_of_viewLs hls)).1
        have hLs : usL.length < 2 ^ 32 := by
          have h1 : 4 + usL.length ≤ (Node.ls usL).units := hu4
          have h2 := hustop'
          have h3 := htopl
          have h4 : x.x.img.us.length ≤ 2 ^ 32 := hL32
          simp only [Handle] at *
          lia
        refine ⟨⟨ua_listAt_holds hbs (by rw [hAW]; exact hlim) (by rw [hAW]; exact ⟨hlb, hl0, hli⟩) _
            (Nat.min_le_left _ _),
          ua_holds_arena hrep.1 hls (by rw [hrep.1.top]; exact hustop') _ (Nat.min_le_right _ _)⟩,
          fun hn0 => Or.inr ⟨2 * lpo + 1, us, ?_, rfl, by lia, Nat.ne_of_gt hus1, ?_, ?_, ?_⟩⟩
        · exact congrArg (fun b => KLoc.env b (2 * lpo + 1)) (hpf hn0).1
        · show 2 * lpo + 1 + cvC.lps.length ≤ 2 * x.x.env.et
          have := (hpf hn0).2
          unfold Env.listWords at hlb
          lia
        · show ConLecheX86.Prove.F5c.u32Of (x.x.env.ews.take x.x.env.et) (2 * lpo + 1 - 1) = cvC.lps.length
          have hws : ws = x.x.env.ews := by rw [← hAW, (hpf hn0).1]; simp [areaWs]
          rw [show 2 * lpo + 1 - 1 = 2 * lpo by lia, ua_u32Of_take_lo _ (by have := (hpf hn0).2; lia), ← hws]
          exact hl0
        · show min cvC.lps.length usL.length < 2 ^ 32
          lia
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed =>
        show x.lo.toNat + ndX + 8 ≤ u.regs.rsp.toBitVec.toNat
        rw [hu40]; unfold cStackSlack at hlo; lia
      case hacc => exact hacc
      case hxacc => exact ⟨trivial, trivial⟩
      case harea => exact harea'
      case hal => show u.regs.rsp.toBitVec.toNat % 16 = 0; rw [hu40]; unfold cStackSlack at hlo; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (FormerSortLoop.end_any hm' (by xent))))
      case hret =>
        intro s6 v6 σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
        have hm6' : Red.instLPHF2 cvC.lps usL cvC.type x.σ = .ok (v6, σ6) := hm6
        have hpk := shape_ctor ha hv hls hf he hl ht hargs hn hfc hm6'
        rw [← hn, ← hsl] at hpk
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, LxK.sigX, ILA.xcells, KLoc.cells]
        simp only [hS, hB]
        xrun hk
        xcut (.peel args.length v6 σ6 x6 φ6 v6 args sl)
        · exact ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlimt, harea, hlo, hφn, hφt⟩, hbx, hbp, h12,
            hres6.1, h12, hpk, rfl, numArgsS_ext hext6 _ _ hna, appArgsAccS_ext hext6 _ _ hargs,
            fun a ha => LiveE.ext hext6 (hlive a ha), hres6.2, LiveE.ext hext6 hlw, hk32, hrep6, hgeo6, hext6,
            Nat.le_trans hφ6 hφ, hext6_pk, hacc.of_geom hgeo6⟩
        · rw [← hsp]
          simp only [FrameSP, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
          simp only [hS, hB]
          xsep hm
        · show 2 ^ 66 + args.length < 2 ^ 68
          lia))

end Arm

end ConLecheX86.F2.Prove.F7.UnitLikeStruct
