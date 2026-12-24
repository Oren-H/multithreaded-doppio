import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopLemmas
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopFound
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCounts
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.Nest.ContainerCuts
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopStrip
import ConLecheX86.F2.Prove.F11.Nest.ContainerModel
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EnvFindI
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer (code)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

theorem area_acc {e : ConLecheX86.Prove.Env.EnvImg} (hA : ConLecheX86.Prove.Env.EnvAcc e) (pre : Bool) :
    WrOK (aB e pre) (8 * (aW e pre).length) := by
  cases pre
  · exact hA.2.2.2
  · exact hA.1

theorem area_geom {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hR : F2.Prove.Env.EnvRep st V img e) (pre : Bool) :
    0 < (aB e pre).toNat ∧ (aB e pre).toNat + 8 * (aW e pre).length ≤ 2 ^ 64 := by
  cases pre
  · exact ⟨hR.rb_geom.1, Nat.le_of_lt hR.rb_geom.2⟩
  · exact hR.eb_geom

/-- The access fact of a run of words at word `p` of an area. -/
theorem run_acc {b : BitVec 64} {len p q : Nat} (h : WrOK b (8 * len)) (hb0 : 0 < b.toNat)
    (hb : b.toNat + 8 * len ≤ 2 ^ 64) (hpq : p + q ≤ len) : WrOK (b + BitVec.ofNat 64 (8 * p)) (4 * (2 * q)) := by
  refine h.within ?_
  rw [show b + BitVec.ofNat 64 (8 * p) - b = BitVec.ofNat 64 (8 * p) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by lia)]
  lia

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env in
theorem crec_in {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) (hA : EnvAcc e) :
    ∃ (pre : Bool) (o : Nat), CRecIn e c rax rdx pre o ∧ aL e pre ≤ (aW e pre).length ∧
      (aB e pre).toNat + 8 * (aW e pre).length ≤ 2 ^ 64 ∧ 0 < (aB e pre).toNat ∧
      WrOK (aB e pre) (8 * (aW e pre).length) ∧ ∃ Oth : SepProp, EnvCells S e = (aB e pre ↦₆₄* aW e pre) ∗ Oth := by
  obtain ⟨o, ⟨hax, hdx, hcr⟩ | ⟨hax, hdx, hcr⟩⟩ := hc
  · obtain ⟨Oth, hO⟩ := env_split (S := S) e true
    exact ⟨true, o, ⟨hax, hdx, hcr⟩, hR.et_le, hR.eb_geom.2, hR.eb_geom.1, hA.1, Oth, hO⟩
  · obtain ⟨Oth, hO⟩ := env_split (S := S) e false
    exact ⟨false, o, ⟨hax, hdx, hcr⟩, hR.rt_le, (Nat.le_of_lt hR.rb_geom.2), hR.rb_geom.1, hA.2.2.2, Oth, hO⟩

theorem loopRegs_next {nd : Nat} {a : IArgs T NC} {t s s' : MachineData} {d : Ind} {g g' : G}
    (h : LoopRegs T L nd a t s d g)
    (hsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12.toBitVec.toNat = g'.i) (h13 : s'.regs.r13.toBitVec.toNat = g'.ents.length)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false)
    (hkp : Kept s s')
    (hi : g'.i ≤ d.caps.ctors.length) (hm : g'.ents.length ≤ g'.i)
    (hmodel : List.filterMapM.loop (ConLecheX86.F2.Prove.F11.Nest.CModel.ctorF T a.fe a.a.C) d.caps.ctors [] a.σ =
      List.filterMapM.loop (ConLecheX86.F2.Prove.F11.Nest.CModel.ctorF T a.fe a.a.C) (d.caps.ctors.drop g'.i) g'.ents.reverse a.σ)
    (hcw : g'.cw.length = 3 * d.caps.ctors.length) (he : EntsOK T a g'.ents g'.cw) (hφ : g'.φ ≤ a.φ) :
    LoopRegs T L nd a t s' d g' := by
  obtain ⟨htsp, hrbx, hrbp, -, -, -, -, h14o, h15o, -, hkept, hS, hB, hs0, hal, hfind, hcrec, -, -, -, -,
    htopl, hroomle, hroomok⟩ := h
  refine ⟨by rw [hsp]; exact htsp, by rw [hbx]; exact hrbx, by rw [hbp]; exact hrbp, h12, h13, hi, hm,
    by rw [h14]; exact h14o, by rw [h15]; exact h15o, hdf, ?_, hS, hB, hs0, hal, hfind, hcrec, hmodel, hcw, he, hφ,
    htopl, hroomle, hroomok⟩
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hkp
  exact ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩

/-- A live expression node is not handle 0 and lies below
`2^32`, its three words inside the arena. -/
theorem live_facts' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> lia
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by lia, by lia, by lia, by lia⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-- The name unit of a constant node, zero-extended (`movl 8(%r15,%rdx,4), %eax`): its value. -/
theorem lo_valU {us : List (BitVec 32)} {j v : Nat} (h : (us.getD j 0).toNat = v) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = v := by
  have h' : (us.getD j 0#32).toNat = v := h
  have := (us.getD j 0#32).isLt
  simp only [BitVec.toNat_setWidth]; lia

theorem lo32_of {w : BitVec 64} {v : Nat} (h : ConLecheX86.Prove.Store.fld w 0 32 = v) :
    BitVec.setWidth 32 w = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem hi32_of {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : ConLecheX86.Prove.Store.fld w 32 32 = v) :
    BitVec.setWidth 32 (w >>> k) = BitVec.ofNat 32 v := by
  subst hk
  apply BitVec.eq_of_toNat_eq
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

theorem hi64_of {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : ConLecheX86.Prove.Store.fld w 32 32 = v) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [hi_val hk h, BitVec.toNat_ofNat]
  have := fld_lt w 32 32
  lia

/-- The memory of a run split into the cells it touches and the rest, the rest behind one name. -/
theorem wpS_rest {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A X : SepProp} (h : P ⊢ A ∗ X) (k : ∀ F, F = X → wpS p Q E s (SepProp.Satisfies (A ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => Satisfies.mono h hm) (k X rfl)

set_option maxHeartbeats 16000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 80 ≤ nd)
    (hty : TierTypes T) (hnm : TierNames T)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (a : IArgs T NC) (R : SepProp) (ra : Int64) (t : MachineData) (d : Ind) (g : G) :
    (cuts T L nd a R ra t).Region ((nestContainerC T L nd).Outcome 0 a R ra t) (.loop d g) := by
  have hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code_ib_nest_container k := hk
  xenter hk
  have hLR : LoopRegs T L nd a t s d g := hpre
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, hiN, hmi, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hfind, hcrec, hmodel, hcwl, hents, hφ, htopl, hroomle, hroomok⟩ := hpre
  obtain ⟨⟨h14a, h15a, ⟨hrdi0, hCname⟩, hrep, hφt, hlim, hneed, hroom0⟩, hE⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  have hrw : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hcl : (g.w0 :: g.cw).length = 3 * d.caps.ctors.length + 1 := by simp [hcwl]
  delta loopMem
  xstep 3
  case ht =>
    rename_i hge
    have hiN' : g.i = d.caps.ctors.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge
      lia
    xrun hk
    xrun hk
    xend
    have hEr := L.ok _ _ _ _ hrep.2.2.1
    have hl : List.filterMapM.loop (ConLecheX86.F2.Prove.F11.Nest.CModel.ctorF T a.fe a.a.C) d.caps.ctors [] a.σ = .ok (g.ents, a.σ) := by
      rw [hmodel, hiN', List.drop_length, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_nil, List.reverse_reverse]
    have hnp := nPcOf_lt (crec_ind_np hcrec) (ents_np T hEr hl)
    have hn32 : d.caps.ctors.length < 2 ^ 32 := by
      rw [← hcrec.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact fld_lt _ _ _
    have hlen : g.ents.length < 2 ^ 64 := by have := s.regs.r13.toBitVec.isLt; lia
    have hr13' : s.regs.r13.toBitVec = BitVec.ofNat 64 g.ents.length := by
      apply BitVec.eq_of_toNat_eq; rw [hr13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
    have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by lia
    have htl := t.regs.rsp.toBitVec.isLt
    have hrll := a.rl.isLt
    have htopn : (topC T a d).toNat = a.rt.toNat + 8 + 24 * d.caps.ctors.length := by
      simp only [topC, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hci : @nestContainer RState T.I a.fe a.a.C a.σ =
        .ok (some (nPcOf d g.ents, g.ents.map fun c => (c.1, c.2.2)), a.σ) := by
      revert hl
      generalize g.ents = e
      intro hl
      rw [ConLecheX86.F2.Prove.F11.Nest.CModel.container_ind T hfind hl]
      cases e <;> rfl
    have hnf : ∀ c ∈ g.ents.map (fun c => (c.1, c.2.2)), 3 * c.2 < 2 ^ 32 := by
      intro c hc
      obtain ⟨n, q, hq⟩ := @Drv.ClsCtor.strips_of_nestContainer RState T.I a.fe a.a.C _ a.σ a.σ hci c hc
      have hwf : (@IndCtx.store RState T.I a.σ).WF := by rw [T.store_eq]; exact hrep.1.wf
      exact @Drv.CtorField.three_field_lt RState T.I n c.2 c.1.type q a.σ a.σ hwf hq
    unfold nestContainerC
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (some (nPcOf d g.ents, g.ents.map fun c => (c.1, c.2.2))) a.σ a.x g.φ (topC T a d)
      ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hci, ⟨?_, hnp, by rw [List.length_map]; lia, by
        intro c hc
        obtain ⟨c0, hc0, e⟩ := List.mem_map.mp hc
        rw [← e]; exact hents.2.2 c0 hc0, hnf⟩, hrep,
        ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩, hka, Store.Ext.refl _, hφ, fun _ _ _ => rfl, by lia,
        hroomok⟩ rfl ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show (BitVec.ofNat 64 (nPcOf d g.ents)).toNat = nPcOf d g.ents
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
    · rw [htsp, frame9s hlo (by lia)]
      rw [List.set_cons_zero, hr13'] at hm
      have hcts := cts_out (E := a.a.E) (rt := a.rt) hcwl (by lia) htopn hents.1 hents.2.1
      have P : ∀ {x v : BitVec 64} {Q Q' : SepProp}, (Q ⊢ Q') → (x ↦₆₄ v ∗ Q ⊢ memRegion x 8 ∗ Q') :=
        fun h => sepConj_mono (pointsTo64_memRegion _ _) h
      have hm' := Satisfies.mono (sepConj_mono hcts (P (P (P (P (P (P (P (P (P (P (entails_refl _)))))))))))) hm
      simp only [ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.out, MachineData.noMem, emp_sepConj]
      xsep hm'
  case h.hf =>
    rename_i hlt
    have hi : g.i < d.caps.ctors.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; lia
    have hEr := L.ok _ _ _ _ hrep.2.2.1
    have hlw := area_lim hEr d.pre
    have hls := hcrec.2.2.2.2.2.2.2.2.2.2.2
    have hrbx' : s.regs.rbx.toBitVec = aB (L.img a.x.env) d.pre + BitVec.ofNat 64
        (8 * ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) d.pre).getD (d.o + 4) 0) 32 32) := hrbx
    generalize hpdef : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) d.pre).getD (d.o + 4) 0) 32 32 = p
      at hrbx' hls
    have hq : p + ConLecheX86.Prove.Env.listWords d.caps.ctors.length ≤ (aW (L.img a.x.env) d.pre).length :=
      Nat.le_trans hls.1 hlw
    obtain ⟨Oth, hEC⟩ := env_split (S := a.S) (L.img a.x.env) d.pre
    have hsp := list_split (aB (L.img a.x.env) d.pre) (aW (L.img a.x.env) d.pre) p
      (ConLecheX86.Prove.Env.listWords d.caps.ctors.length) hq
    have hvl : (halves (((aW (L.img a.x.env) d.pre).drop p).take
        (ConLecheX86.Prove.Env.listWords d.caps.ctors.length))).length =
        2 * ConLecheX86.Prove.Env.listWords d.caps.ctors.length := by
      rw [length_halves, List.length_take, List.length_drop]; lia
    have hlwn : g.i + 1 < 2 * ConLecheX86.Prove.Env.listWords d.caps.ctors.length := by
      unfold ConLecheX86.Prove.Env.listWords; lia
    have hgeo := area_geom hEr d.pre
    have hwL := run_acc (area_acc (L.acc _ _ _ hka.2.2.1) d.pre) hgeo.1 hgeo.2 hq
    rw [← hrbx', ← hvl] at hwL
    have hi62 : s.regs.r12.toBitVec.toNat < 2 ^ 62 := by
      have := hls.2.1; have := fld_lt ((aW (L.img a.x.env) d.pre).getD p 0) 0 32
      simp only [ConLecheX86.Prove.Env.u32At] at *; lia
    have hnmv : ((halves (((aW (L.img a.x.env) d.pre).drop p).take
        (ConLecheX86.Prove.Env.listWords d.caps.ctors.length))).getD (s.regs.r12.toBitVec.toNat + 1) 0#32).toNat =
        d.caps.ctors[g.i] := by
      rw [hr12, cell_u32 (by unfold ConLecheX86.Prove.Env.listWords; lia) hq]; exact hls.2.2 g.i hi
    have hnmN : IsNameN a.σ.store d.caps.ctors[g.i] :=
      ((hnm a.fe a.x a.σ hrep) a.a.C _ hfind).1 _ (List.getElem_mem hi)
    have hφ64 : g.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC, hsp, ← hrbx']
    xstep 1
    refine wpS_callEnvFindI T L (F := ?fr1) (by xtgt) hef a a.x a.σ g.φ (topC T a d) emp d.caps.ctors[g.i] ?mem1
      (by show s.regs.r14.toBitVec = a.S; rw [h14, hS]) (by show s.regs.r15.toBitVec = a.B; rw [h15, hB])
      (by show (BitVec.setWidth 64 _).toNat = _; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
            have := ((halves (((aW (L.img a.x.env) d.pre).drop p).take
              (ConLecheX86.Prove.Env.listWords d.caps.ctors.length))).getD
                (s.regs.r12.toBitVec.toNat + 1) 0#32).isLt; lia)]; exact hnmv)
      hnmN hrep hφ64 hka harea8 (by show a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia)
      (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) hdf ?ret1 ?end1
    case mem1 =>
      simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC, hsp, ← hrbx']
      xent
    case end1 =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case ret1 =>
    intro s2 φ2 hφ2 hfa2 hdi2 _ _ _
    unfold FindAns at hfa2
    have hdrop : d.caps.ctors.drop g.i = d.caps.ctors[g.i] :: d.caps.ctors.drop (g.i + 1) :=
      List.drop_eq_getElem_cons hi
    cases hfv : a.fe.findV a.σ.store d.caps.ctors[g.i] with
    | none =>
      simp only [hfv] at hfa2
      obtain ⟨hax2, hdx2⟩ := hfa2
      xrun hk
      have hn1 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
        rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; lia
      xcut (.loop d ⟨g.i + 1, φ2, g.ents, g.w0, g.cw, g.w8, g.w16⟩)
      · exact loopRegs_next T L hLR rfl rfl rfl hn1 hr13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          (by show g.i + 1 ≤ d.caps.ctors.length; lia) (by show g.ents.length ≤ g.i + 1; lia)
          (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_none T (ConLecheX86.F2.Prove.F11.Nest.CModel.F_find_none T hfv)]) hcwl hents
          (by show φ2 ≤ a.φ; lia)
      · simp only [IAt] at hm
        simp only [loopMem]
        xsep hm
      · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
        lia
    | some ciF2 =>
      simp only [hfv] at hfa2
      obtain ⟨pre, o, ⟨hax, hdx, hcr⟩, hlimw, hbg, hb0, hwb, Oth2, hEC2⟩ :=
        crec_in (S := a.S) hfa2 hEr (L.acc _ _ _ hka.2.2.1)
      have ho6 := hcr.1
      have hlw2 := Nat.le_trans ho6 hlimw
      have hax' : s2.regs.rax.toBitVec = aB (L.img a.x.env) pre + BitVec.ofNat 64 (8 * o) := hax
      have hraxN : s2.regs.rax.toBitVec.toNat = (aB (L.img a.x.env) pre).toNat + 8 * o := by
        rw [hax', BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have i0d : (s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8 = o := by
        rw [BitVec.toNat_sub, hraxN]; lia
      have i0m : (s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat % 8 = 0 := by
        rw [BitVec.toNat_sub, hraxN]; lia
      have i16d : (s2.regs.rax.toBitVec + 16#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 2 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have i16m : (s2.regs.rax.toBitVec + 16#64 - aB (L.img a.x.env) pre).toNat % 8 = 0 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have i24d : (s2.regs.rax.toBitVec + 24#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 3 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have i24m : (s2.regs.rax.toBitVec + 24#64 - aB (L.img a.x.env) pre).toNat % 8 = 0 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have i28d : (s2.regs.rax.toBitVec + 28#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 3 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have i28m : (s2.regs.rax.toBitVec + 28#64 - aB (L.img a.x.env) pre).toNat % 8 = 4 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have hoA : ∀ c : Nat, c < 48 → (s2.regs.rax.toBitVec + BitVec.ofNat 64 c - aB (L.img a.x.env) pre).toNat = 8 * o + c :=
        fun c hc => by rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
      have hoL : ∀ c : Nat, c < 48 → (8 * o + c) / 8 < (aW (L.img a.x.env) pre).length := fun c hc => by lia
      have hbA : ∀ c : Nat, c + 4 ≤ 48 → RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 c) 4 := fun c hc =>
        (RdOK.of_wr hwb).within (by rw [hoA c (by lia)]; lia)
      have b8 : RdOK (s2.regs.rax.toBitVec + 8#64) 4 := hbA 8 (by decide)
      have b12 : RdOK (s2.regs.rax.toBitVec + 12#64) 4 := hbA 12 (by decide)
      have b16 : RdOK (s2.regs.rax.toBitVec + 16#64) 4 := hbA 16 (by decide)
      have b24 : RdOK (s2.regs.rax.toBitVec + 24#64) 4 := hbA 24 (by decide)
      have b28 : RdOK (s2.regs.rax.toBitVec + 28#64) 4 := hbA 28 (by decide)
      have rLo : ∀ (c : Nat), c < 48 → c % 8 = 0 → ∀ {P F : SepProp}, (P ⊢ (aB (L.img a.x.env) pre ↦₆₄* aW (L.img a.x.env) pre) ∗ F) →
          MemRd (Satisfies P) (s2.regs.rax.toBitVec + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD
            ((s2.regs.rax.toBitVec + BitVec.ofNat 64 c - aB (L.img a.x.env) pre).toNat / 8) 0#64)) :=
        fun c hc h8 _ _ h => X86WP.Heap.MemRd.of_words64_in_low (w := .W32) h rfl (by rw [hoA c hc]; lia) (by rw [hoA c hc]; exact hoL c hc)
      have rHi : ∀ (c : Nat), c < 48 → c % 8 = 4 → ∀ {P F : SepProp}, (P ⊢ (aB (L.img a.x.env) pre ↦₆₄* aW (L.img a.x.env) pre) ∗ F) →
          MemRd (Satisfies P) (s2.regs.rax.toBitVec + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD
            ((s2.regs.rax.toBitVec + BitVec.ofNat 64 c - aB (L.img a.x.env) pre).toNat / 8) 0#64 >>>
              (8 * ((s2.regs.rax.toBitVec + BitVec.ofNat 64 c - aB (L.img a.x.env) pre).toNat % 8)))) :=
        fun c hc h8 _ _ h => X86WP.Heap.MemRd.of_words64_in_at (w := .W32) h rfl (by rw [hoA c hc]; show _ + 4 ≤ 8; lia)
          (by rw [hoA c hc]; exact hoL c hc)
      simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2]
      have hid := fun (_ : Unit) => (⟨hnd, hty, hsb, hsl, hmem, hLR, htsp, hr12, h14, h15, hdf, hS, hB, hargs, hacc,
        hal, hmodel, hents, hφ, htopl, hE, hCname, hrep, hlim, hka, hra, harea, hneed', hs72, hi62, hφ2, hdrop, hfv,
        hdx, hcr, hb0, hEC2, i0d, i16d, i24d, i28d, i28m⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _)
      clear hnd hty hnm hef hsb hsl hmem hLR htsp hrbx hrbp hr12 h14 h15 hdf hkept hS hB hs0 hargs hacc hal hfind
        hcrec hmodel hents hφ htopl hroomok hE h14a h15a hrdi0 hCname hrep hφt hlim hneed hroom0 hka hra harea
        hneed' hs72 hts hlt hEr hlw hpdef hrbx' hls hq hEC hsp hvl hlwn hgeo hwL hi62 hnmv hnmN hφ64 harea8 hφ2 hdi2
        hdrop hfv hfa2 hax hdx hcr hb0 hEC2 hax' i0d i0m i16d i16m i24d i24m i28d i28m
      xstep 2
      focus xrun hk
      rotate_left 1
      xstep 2
      focus xrun hk
      rotate_left 1
      xstep 2
      refine ConLecheX86.F2.Store.Given.wpS_rd (rLo 24 (by decide) (by decide) (by xent)) (fun _ => ?_)
      xstep 1
      refine ConLecheX86.F2.Store.Given.wpS_rd (rHi 28 (by decide) (by decide) (by xent)) (fun _ => ?_)
      xstep 2
      refine ConLecheX86.F2.Store.Given.wpS_rd (rLo 16 (by decide) (by decide) (by xent)) (fun _ => ?_)
      xrun hk
      all_goals (refine match hid () with
        | ⟨hnd, hty, hsb, hsl, hmem, hLR, htsp, hr12, h14, h15, hdf, hS, hB, hargs, hacc, hal, hmodel, hents, hφ,
          htopl, hE, hCname, hrep, hlim, hka, hra, harea, hneed', hs72, hi62, hφ2, hdrop, hfv, hdx, hcr, hb0, hEC2,
          i0d, i16d, i24d, i28d, i28m⟩ => ?_; clear hid)
      ·
        have hb5 : BitVec.setWidth 8 ((aW (L.img a.x.env) pre).getD
            ((s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8) 0#64) = 5#8 := by assumption
        rw [i0d] at hb5
        have hk5 : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD o 0) 0 8 = 5 := by
          have := congrArg BitVec.toNat hb5; rw [tag_byte] at this; exact this
        obtain ⟨cvF2, np, nf, ind, rfl⟩ := kind5 hcr hk5
        have hcr' := hcr
        obtain ⟨-, hname, hlpsL, htyw0, -, -, hnpw, hnfw⟩ := hcr'
        have htyw : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 2) 0#64) 0 32 = cvF2.type := htyw0
        have hty32 : @LT.lt Nat instLTNat cvF2.type (2 ^ 32) := by
          have := fld_lt ((aW (L.img a.x.env) pre).getD (o + 2) 0#64) 0 32
          rw [htyw] at this; exact this
        have hrcx : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD (o + 3) 0#64 >>> (8 * 4))) =
            BitVec.ofNat 64 nf :=
          BitVec.eq_of_toNat_eq (by
            rw [hi_val (w := (aW (L.img a.x.env) pre).getD (o + 3) 0#64) rfl hnfw, BitVec.toNat_ofNat]
            have := fld_lt ((aW (L.img a.x.env) pre).getD (o + 3) 0) 32 32; lia)
        have hr24 : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD (o + 3) 0#64)) =
            BitVec.ofNat 64 np :=
          BitVec.eq_of_toNat_eq (by
            rw [lo_val (w := (aW (L.img a.x.env) pre).getD (o + 3) 0#64) hnpw, BitVec.toNat_ofNat]
            have := fld_lt ((aW (L.img a.x.env) pre).getD (o + 3) 0) 0 32; lia)
        have hrsi : BitVec.setWidth 64 (BitVec.setWidth 32 ((aW (L.img a.x.env) pre).getD (o + 2) 0#64)) =
            BitVec.ofNat 64 cvF2.type :=
          BitVec.eq_of_toNat_eq (by
            rw [lo_val (w := (aW (L.img a.x.env) pre).getD (o + 2) 0#64) htyw, BitVec.toNat_ofNat]
            have := fld_lt ((aW (L.img a.x.env) pre).getD (o + 2) 0) 0 32; lia)
        have hnp32 : np < 2 ^ 32 := by rw [← hnpw]; exact fld_lt _ _ _
        have hnf32 : nf < 2 ^ 32 := by rw [← hnfw]; exact fld_lt _ _ _
        have hlive : LiveE a.σ.store cvF2.type := (hty a.fe a.x a.σ hrep) _ _ hfv
        rw [i24d, i28d, i28m, i16d, hrcx, hr24, hrsi]
        have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        xcallRe hsb with (⟨a.σ, a.x.img, topC T a d⟩ : ConLecheX86.F2.Prove.F11.G0.BArgs RState)
        case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
        case hroom => lia
        case hD => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem,
            Reg64s.get64, Reg64s.set64, StoreCells2, IbRoom]
          rw [hlo', h14, h15, hS, hB]
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => rfl
        case hargs =>
          simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            T.store_eq]
          refine ⟨⟨hrep.1.wf2, hrep.1.arena⟩, ?_⟩
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
          exact hlive
        case hacc =>
          simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [h14, h15, hS, hB]
          exact ⟨hka.1.2.1, RdOK.of_wr hra.2.1⟩
        case hstk =>
          have := (harea.below (n := 80) (by lia)).guard (slack := 0) (by
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
          simp only [Reg64s.get64]
          rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 80#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact this
        case hend =>
          intro ra' a' s' hends hm'
          exact hends.elim
        case hret =>
          intro s3 hres
          obtain ⟨r, hrun, hrax⟩ := hres
          simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hrun hrax
          have hrun' : @stripPis RState T.I (np + nf) cvF2.type a.σ = .ok (r, a.σ) := by
            have e1 : (BitVec.ofNat 64 nf + BitVec.ofNat 64 np).toNat = np + nf := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
            have e2 : (BitVec.ofNat 64 cvF2.type).toNat = cvF2.type := by rw [BitVec.toNat_ofNat]; lia
            rw [e1, e2] at hrun; exact hrun
          xrun hk
          ·
            have hnz : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
            cases r with
            | none =>
              exfalso
              apply beq_eq_false_iff_ne.mp hnz
              apply BitVec.eq_of_toNat_eq
              rw [hrax]; rfl
            | some q =>
            obtain ⟨tys, rest⟩ := q
            have hlq := cl_strip_live T hrep.1.wf (np + nf) hlive hrun'
            obtain ⟨hq0, hq3, hwl32, hql, hq32⟩ := live_facts' hrep.1 hlq
            have hrax3 : s3.regs.rax.toBitVec.toNat = rest := hrax
            have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = rest := by
              simp only [BitVec.toNat_setWidth]; rw [hrax3]; lia
            xcallRe hsl with (⟨a.σ.store, a.x.img, rest⟩ : ConLecheX86.F2.Prove.F5.Spine.SpArgs)
            case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
            case hroom => lia
            case hD => lia
            case hmem =>
              simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells,
                callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
              rw [hlo', h14, h15, hS, hB]
              xent
            case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
            case hdf => rfl
            case hargs =>
              simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64]
              exact ⟨hrep.1, hlq, hrdi⟩
            case hacc =>
              simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64]
              rw [h15, hB]
              exact hka.1.2.1
            case hstk =>
              have := (harea.below (n := 80) (by lia)).guard (slack := 0) (by
                rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
              simp only [Reg64s.get64]
              rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 80#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              exact this
            case hend =>
              intro ra' a' s' hends hm'
              exact hends.elim
            case hret =>
              intro s4 hres
              obtain ⟨kk, hh, hnum, happ, hraxk, hrdx, hlh⟩ := hres
              simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hraxk hrdx
              have hlh' : LiveE a.σ.store hh := hlh
              obtain ⟨hh0, hh3, -, hhl, hh32⟩ := live_facts' hrep.1 hlh'
              obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlh'
              have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
              have hB15 : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [hB']; exact hka.1.2.1
              have hChb := handle_bounds hrep.1.wf hCname.choose_spec
              have hC32 : @LT.lt Nat instLTNat a.a.C (2 ^ 32) := hChb.2
              simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64, afterCall]
              rw [hlo']
              have hid := fun (_ : Unit) => (⟨hLR, hr12, h14, h15, hS, hB, hmodel, hents, hφ, hE, hrep, hneed',
                hs72, hφ2, hdrop, hdx, hEC2, i0d, i16d, i24d, i28d, i28m, hk5, hfv, hcr, hname, hlpsL, hnfw, htyw,
                hty32, hr24, hnf32, hlive, hlo', hrax, hrun', hq32, happ, hv, hB', hC32⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
                _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
              have hhu : s4.regs.rdx.toBitVec.toNat < a.x.img.us.length := by rw [hrdx]; lia
              have hhn : s4.regs.rdx.toBitVec.toNat + 2 < a.x.img.us.length := by rw [hrdx]; lia
              clear hnd hty hsb hsl hmem hLR htsp hr12 h14 h15 hdf hS hB hargs hacc hal hmodel hents hφ htopl hE
                hCname hrep hlim hka hra harea hneed' hs72 hi62 hφ2 hdrop hdx hb0 hEC2 i0d i16d i24d i28d i28m hb5
                hk5 hfv hcr hname hlpsL htyw0 hnpw hnfw htyw hty32 hrcx hr24 hrsi hnp32 hnf32 hlive hlo' hnz hrun
                hrax hrun' hlq hq0 hq3 hwl32 hql hq32 hrax3 hrdi hnum happ hraxk hlh hlh' hv hB' hChb hC32
              refine wpS_rest (A := X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec a.x.img.us ∗
                ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ s2.regs.rdx.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s2.regs.rax.toBitVec) ∗
                (aB (L.img a.x.env) pre ↦₆₄* aW (L.img a.x.env) pre) ∗
                ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (nPcOf d g.ents)) ∗
                ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 a.a.C) ∗
                (a.rt ↦₆₄* (g.w0 :: g.cw))) (X := ?XX) (by xent) ?_
              intro F hF
              refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_tag (by xent) hhu) (fun _ => ?_)
              xstep 2
              focus xrun hk
              rotate_left 1
              refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 8 2 (by xent) rfl hhn) (fun _ => ?_)
              xstep 3
              focus xrun hk
              rotate_left 1
              xstep 4
              refine ConLecheX86.F2.Store.Given.wpS_rd (rLo 8 (by decide) (by decide) (by xent)) (fun _ => ?_)
              xstep 2
              refine ConLecheX86.F2.Store.Given.wpS_rd (rLo 16 (by decide) (by decide) (by xent)) (fun _ => ?_)
              xstep 2
              refine ConLecheX86.F2.Store.Given.wpS_rd (rHi 28 (by decide) (by decide) (by xent)) (fun _ => ?_)
              xstep 3
              refine ConLecheX86.F2.Store.Given.wpS_rd (rHi 12 (by decide) (by decide) (by xent)) (fun _ => ?_)
              xstep 6
              focus xrun hk
              rotate_left 1
              refine ConLecheX86.F2.Store.Given.wpS_rd (rLo 24 (by decide) (by decide) (by xent)) (fun _ => ?_)
              xrun hk
              rotate_left 1
              all_goals subst hF
              all_goals (refine match hid () with
                | ⟨hLR, hr12, h14, h15, hS, hB, hmodel, hents, hφ, hE, hrep, hneed', hs72, hφ2, hdrop, hdx, hEC2,
                  i0d, i16d, i24d, i28d, i28m, hk5, hfv, hcr, hname, hlpsL, hnfw, htyw, hty32, hr24, hnf32, hlive,
                  hlo', hrax, hrun', hq32, happ, hv, hB', hC32⟩ => ?_; clear hid)
              ·
                have hne4 : (BitVec.setWidth 8 (a.x.img.us.getD s4.regs.rdx.toBitVec.toNat 0#32) == 4#8) = false := by
                  assumption
                rw [hrdx] at hne4
                have hnc : ∀ n' us, v ≠ .const n' us := by
                  rintro n' us rfl
                  apply beq_eq_false_iff_ne.mp hne4
                  apply BitVec.eq_of_toNat_eq
                  rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte]; exact (cl_head_tag hrep.1 hv).2 ⟨n', us, rfl⟩
                have hF : ConLecheX86.F2.Prove.F11.Nest.CModel.ctorF T a.fe a.a.C d.caps.ctors[g.i] a.σ = .ok (none, a.σ) := by
                  rw [ConLecheX86.F2.Prove.F11.Nest.CModel.F_head T hrep.1.wf hfv hrun' hq32 happ hv]
                  cases v with
                  | const n' us => exact absurd rfl (hnc n' us)
                  | _ => rfl
                have hn1 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
                  rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; lia
                xcut (.loop d ⟨g.i + 1, φ2, g.ents, g.w0, g.cw, s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec⟩)
                · exact loopRegs_next T L hLR rfl rfl rfl hn1 hr13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
                    (by show g.i + 1 ≤ d.caps.ctors.length; lia) (by show g.ents.length ≤ g.i + 1; lia)
                    (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_none T hF]) hcwl hents
                    (by show φ2 ≤ a.φ; lia)
                · simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2, StoreCells2, IbRoom]
                  rw [hB'] at hm
                  xsep hm
                · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
                  lia
              all_goals
                have ht4 : BitVec.setWidth 8 (a.x.img.us.getD s4.regs.rdx.toBitVec.toNat 0#32) = 4#8 := by assumption
                rw [hrdx] at ht4
                have hc4 : ConLecheX86.Prove.Store.fld (hdrAt a.x.img.us hh) 0 8 = 4 := by
                  have := congrArg BitVec.toNat ht4
                  rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte] at this; exact this
                obtain ⟨n', us, rfl⟩ := (cl_head_tag hrep.1 hv).1 hc4
                obtain ⟨hnm', hh2⟩ := cl_const_name hrep.1 hv
                have hh1 : hh + 2 < a.x.img.us.length := by lia
                have hdx' : s2.regs.rdx.toBitVec = aB (L.img a.x.env) pre := hdx
                have hname' : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 0 32 =
                    cvF2.name := hname
                have hlpsL' : Env.ListAt (aW (L.img a.x.env) pre) (aL (L.img a.x.env) pre)
                    (ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32) cvF2.lps := hlpsL
                have hnm32 : @LT.lt Nat instLTNat cvF2.name (2 ^ 32) := by
                  have := fld_lt ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 0 32
                  rw [hname'] at this; exact this
                have i8d : (s2.regs.rax.toBitVec + 8#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 1 := by
                  rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
                have i12d : (s2.regs.rax.toBitVec + 12#64 - aB (L.img a.x.env) pre).toNat / 8 = o + 1 := by
                  rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
                have i12m : (s2.regs.rax.toBitVec + 12#64 - aB (L.img a.x.env) pre).toNat % 8 = 4 := by
                  rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN]; simp only [BitVec.toNat_ofNat]; lia
                have hX : (s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64).toNat = 3 * g.ents.length := by
                  rw [BitVec.toNat_add, BitVec.toNat_mul, hr13]; simp only [BitVec.toNat_ofNat]; lia
                have hlps : LpsEnv a.a.E (s2.regs.rdx.toBitVec + BitVec.ofNat 64
                    (ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32) * 8#64)
                    cvF2.lps := by
                  rw [← hE, hdx']
                  refine ⟨ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32, ?_⟩
                  have h8 : BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld
                      ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32) * 8#64 =
                      BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld
                        ((aW (L.img a.x.env) pre).getD (o + 1) 0#64) 32 32) := by
                    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
                  rw [h8]
                  revert hlpsL'
                  cases pre
                  · intro hl; exact Or.inr ⟨rfl, hl⟩
                  · intro hl; exact Or.inl ⟨rfl, hl⟩
                have hmn : g.ents.length < d.caps.ctors.length := by lia
              ·
                have hneC : (BitVec.setWidth 64 (a.x.img.us.getD (s4.regs.rdx.toBitVec.toNat + 2) 0#32) ==
                    BitVec.ofNat 64 a.a.C) = false := by assumption
                rw [hrdx] at hneC
                have hn'C : n' ≠ a.a.C := by
                  intro he; apply beq_eq_false_iff_ne.mp hneC; apply BitVec.eq_of_toNat_eq
                  rw [lo_valU hnm', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; exact he
                have hF : ConLecheX86.F2.Prove.F11.Nest.CModel.ctorF T a.fe a.a.C d.caps.ctors[g.i] a.σ = .ok (none, a.σ) := by
                  rw [ConLecheX86.F2.Prove.F11.Nest.CModel.F_head T hrep.1.wf hfv hrun' hq32 happ hv]; simp [hn'C]
                have hn1 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
                  rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; lia
                xcut (.loop d ⟨g.i + 1, φ2, g.ents, g.w0, g.cw, s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec⟩)
                · exact loopRegs_next T L hLR rfl rfl rfl hn1 hr13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
                    (by show g.i + 1 ≤ d.caps.ctors.length; lia) (by show g.ents.length ≤ g.i + 1; lia)
                    (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_none T hF]) hcwl hents
                    (by show φ2 ≤ a.φ; lia)
                · simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2, StoreCells2, IbRoom]
                  rw [hB'] at hm
                  xsep hm
                · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
                  lia
              all_goals
                have hC' : BitVec.setWidth 64 (a.x.img.us.getD (s4.regs.rdx.toBitVec.toNat + 2) 0#32) =
                    BitVec.ofNat 64 a.a.C := by assumption
                rw [hrdx] at hC'
                have hn'C : n' = a.a.C := by
                  have := congrArg BitVec.toNat hC'
                  rw [lo_valU hnm', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this; exact this
                have hF : ConLecheX86.F2.Prove.F11.Nest.CModel.ctorF T a.fe a.a.C d.caps.ctors[g.i] a.σ = .ok (some (cvF2, np, nf), a.σ) := by
                  rw [ConLecheX86.F2.Prove.F11.Nest.CModel.F_head T hrep.1.wf hfv hrun' hq32 happ hv]; simp [hn'C]
                have hn1 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
                  rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; lia
                have hn13 : (s.regs.r13.toBitVec + 1#64).toNat = (g.ents ++ [(cvF2, np, nf)]).length := by
                  rw [BitVec.toNat_add, hr13]; simp only [BitVec.toNat_ofNat, List.length_append,
                    List.length_singleton]; lia
                simp only [i8d, i16d, i28d, i28m, i12d, i12m, i24d, hX, lo32_of hname', lo32_of htyw,
                  hi32_of (w := (aW (L.img a.x.env) pre).getD (o + 3) 0#64) rfl hnfw,
                  hi64_of (w := (aW (L.img a.x.env) pre).getD (o + 1) 0#64) rfl rfl, hr24]
                rw [getD_set_cons2, getD_cons1, cts_cons]
                generalize hcwd : cwNext g.cw g.ents.length _ _ _ = cw'
              ·
                have hr13ne : (s.regs.r13.toBitVec == 0#64) = false := by assumption
                have hm0 : g.ents ≠ [] := by
                  intro h0; apply beq_eq_false_iff_ne.mp hr13ne; apply BitVec.eq_of_toNat_eq
                  rw [hr13, h0]; rfl
                have hnpc : nPcOf d (g.ents ++ [(cvF2, np, nf)]) = nPcOf d g.ents := by
                  cases hge : g.ents with
                  | nil => exact absurd hge hm0
                  | cons c cs => rfl
                xcut (.loop d ⟨g.i + 1, φ2, g.ents ++ [(cvF2, np, nf)], g.w0, cw', s2.regs.rax.toBitVec,
                  s2.regs.rdx.toBitVec⟩)
                · subst hcwd
                  exact loopRegs_next T L hLR rfl rfl rfl hn1 hn13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
                    (by show g.i + 1 ≤ d.caps.ctors.length; lia)
                    (by show (g.ents ++ [(cvF2, np, nf)]).length ≤ g.i + 1
                        simp only [List.length_append, List.length_singleton]; lia)
                    (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_some T hF]
                        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append])
                    (by rw [length_cwNext]; exact hcwl)
                    (ents_step T hcwl hmn hents hnm32 hty32 hnf32 hlps hlive _ _)
                    (by show φ2 ≤ a.φ; lia)
                · simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2, StoreCells2, IbRoom]
                  rw [hnpc]; rw [hB'] at hm
                  xsep hm
                · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
                  lia
              ·
                have h0 : s.regs.r13.toBitVec = 0#64 := by assumption
                have hz : g.ents = [] := by
                  have := congrArg BitVec.toNat h0
                  rw [hr13] at this
                  exact List.eq_nil_of_length_eq_zero this
                have hnpc : nPcOf d (g.ents ++ [(cvF2, np, nf)]) = np := by rw [hz]; rfl
                xcut (.loop d ⟨g.i + 1, φ2, g.ents ++ [(cvF2, np, nf)], g.w0, cw', s2.regs.rax.toBitVec,
                  s2.regs.rdx.toBitVec⟩)
                · subst hcwd
                  exact loopRegs_next T L hLR rfl rfl rfl hn1 hn13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
                    (by show g.i + 1 ≤ d.caps.ctors.length; lia)
                    (by show (g.ents ++ [(cvF2, np, nf)]).length ≤ g.i + 1
                        simp only [List.length_append, List.length_singleton]; lia)
                    (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_some T hF]
                        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append])
                    (by rw [length_cwNext]; exact hcwl)
                    (ents_step T hcwl hmn hents hnm32 hty32 hnf32 hlps hlive _ _)
                    (by show φ2 ≤ a.φ; lia)
                · simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2, StoreCells2, IbRoom]
                  rw [hnpc]; rw [hB'] at hm
                  xsep hm
                · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
                  lia
          ·
            have h0 : s3.regs.rax.toBitVec = 0#64 := by assumption
            have hrn : r = none := by
              cases r with
              | none => rfl
              | some q =>
                exfalso
                obtain ⟨tys, rest⟩ := q
                have hl := cl_strip_live T hrep.1.wf (np + nf) hlive hrun'
                obtain ⟨hr0, -⟩ := live_facts' hrep.1 hl
                apply hr0
                have := congrArg BitVec.toNat h0
                rw [hrax] at this; exact this
            subst hrn
            have hn1 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
              rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; lia
            xcut (.loop d ⟨g.i + 1, φ2, g.ents, g.w0, g.cw, s2.regs.rax.toBitVec, s2.regs.rdx.toBitVec⟩)
            · exact loopRegs_next T L hLR rfl rfl rfl hn1 hr13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
                (by show g.i + 1 ≤ d.caps.ctors.length; lia) (by show g.ents.length ≤ g.i + 1; lia)
                (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_none T (ConLecheX86.F2.Prove.F11.Nest.CModel.F_strip_none T hfv hrun')]) hcwl hents
                (by show φ2 ≤ a.φ; lia)
            · simp only [ConLecheX86.F2.Prove.F11.G0.stripPisBodyC, ConLecheX86.F2.Prove.F11.G0.stripBodyC, ConLecheX86.F2.Prove.F11.G0.BCells, callEntry, MachineData.noMem, Reg64s.get64,
                Reg64s.set64] at hm
              rw [hlo', h14, h15, hS, hB] at hm
              simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2, StoreCells2, IbRoom]
              xsep hm
            · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
              lia
      ·
        exfalso
        have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
        have := congrArg BitVec.toNat h0
        rw [hraxN] at this
        simp only [BitVec.toNat_ofNat] at this
        lia
      ·
        have hne : (BitVec.setWidth 8 ((aW (L.img a.x.env) pre).getD
            ((s2.regs.rax.toBitVec - aB (L.img a.x.env) pre).toNat / 8) 0#64) == 5#8) = false := by assumption
        rw [i0d] at hne
        have hk5 : ConLecheX86.Prove.Store.fld ((aW (L.img a.x.env) pre).getD o 0) 0 8 ≠ 5 := by
          intro h; apply beq_eq_false_iff_ne.mp hne; apply BitVec.eq_of_toNat_eq; rw [tag_byte]; exact h
        have hnc := kind_ne5 hcr hk5
        have hn1 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
          rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; lia
        xcut (.loop d ⟨g.i + 1, φ2, g.ents, g.w0, g.cw, g.w8, g.w16⟩)
        · exact loopRegs_next T L hLR rfl rfl rfl hn1 hr13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
            (by show g.i + 1 ≤ d.caps.ctors.length; lia) (by show g.ents.length ≤ g.i + 1; lia)
            (by rw [hmodel, hdrop, ConLecheX86.F2.Prove.F11.Nest.CModel.loop_none T (ConLecheX86.F2.Prove.F11.Nest.CModel.F_not_ctor T hfv hnc)]) hcwl hents
            (by show φ2 ≤ a.φ; lia)
        · simp only [loopMem, ConLecheX86.F2.Prove.F7.KCells, L.cells, hEC2]
          xsep hm
        · show d.caps.ctors.length - (g.i + 1) < d.caps.ctors.length - g.i
          lia

end ConLecheX86.F2.Prove.F11.Nest.Ctn
