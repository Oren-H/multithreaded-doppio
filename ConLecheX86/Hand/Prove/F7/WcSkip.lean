import ConLecheX86.F2.Prove.F7.WcProjAux
import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.ReduceProj
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcSkip

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

/-! ## The model -/

section Model

/-- Every live node has its spine's argument list. -/
theorem args_some {st : Store} (hwf : st.WF) :
    ∀ (h : Handle) (acc : List Handle), (st.viewE? h).isSome → ∃ L, Red.appArgsAccS st h acc = some L := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro acc hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases hap : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := hap
    obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv
    rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf]
    exact ih f hf (a :: acc) hlf
  · exact ⟨acc, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv (fun f a he => hap ⟨f, a, he⟩) acc⟩

/-- Every live node has its spine's head, a live node. -/
theorem fn_some {st : Store} (hwf : st.WF) :
    ∀ (h : Handle), (st.viewE? h).isSome → ∃ hh, Red.appFnS st h = some hh ∧ (st.viewE? hh).isSome := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases hap : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := hap
    obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv
    rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf]
    exact ih f hf hlf
  · exact ⟨h, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv (fun f a he => hap ⟨f, a, he⟩), hl⟩

variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {σ : RState}

/-- An application whose spine's head is a constant that is no recursor: the cheap loop answers the term itself
and leaves the state as it was. -/
theorem loop_skip_app {pe a b hh cn us : Handle} (hv : σ.store.viewE? pe = some (.app a b))
    (hfn : Red.appFnS σ.store pe = some hh) (hvh : σ.store.viewE? hh = some (.const cn us))
    (hnr : ∀ cv mI rP isK rules, fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r [] pe σ = .ok (pe, σ) := by
  rw [ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.app_done hv hfn hvh rfl (stuck_norec hvh hnr), finH_nil]
  rfl

/-- A constant: the loop answers it itself and leaves the state as it was. -/
theorem loop_skip_const {pe cn us : Handle} (hv : σ.store.viewE? pe = some (.const cn us)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r [] pe σ = .ok (pe, σ) := by
  rw [loop_easy hv rfl, finH_nil]
  rfl

/-- The model's `reduce_proj` at a scrutinee that is no string literal, whose spine's head is a constant that is
no constructor: `none`, the state unchanged (the head is not the projection's constructor, or the certificate's
lookup finds no constructor). -/
theorem rp_skip {sn i pe hh cn us : Handle} {v : NodeE} (hwf : σ.store.WF) (hv : σ.store.viewE? pe = some v)
    (hns : ∀ sh, v ≠ .strLit sh) (hfn : Red.appFnS σ.store pe = some hh)
    (hvh : σ.store.viewE? hh = some (.const cn us)) (hls : ∃ n, σ.store.lsLen? us = some n)
    (hnc : ∀ cv a b c, fe.findV σ.store cn ≠ some (.ctorInfo cv a b c)) :
    reduceProjCoreHF2 fe sn i pe σ = .ok (none, σ) := by
  have hp : ConLecheX86.F2.Prove.F7.ReduceProj.Start pe σ pe σ := ⟨rfl, rfl, v, hv, hns⟩
  cases hfp : fe.findProjV σ.store sn i with
  | none => exact ConLecheX86.F2.Prove.F7.ReduceProj.run_none hp hfp
  | some en =>
    obtain ⟨args, ha⟩ := args_some hwf pe [] (by rw [hv]; rfl)
    obtain ⟨nus, hu⟩ := hls
    by_cases hc : cn = en.ctor ∧ i < en.numFields ∧ args.length = en.numParams + en.numFields ∧
        nus = en.levelParams.length
    · have hlt : en.numParams + i < args.length := by
        rw [hc.2.2.1]; exact Nat.add_lt_add_left hc.2.1 _
      exact ConLecheX86.F2.Prove.F7.ReduceProj.run_take hp hfp hfn hvh ha hu hc
        (List.getElem?_eq_getElem hlt) (ConLecheX86.F2.Prove.F7.ReduceProj.cert_other hnc)
    · exact ConLecheX86.F2.Prove.F7.ReduceProj.run_condfalse hp hfp hfn hvh ha hu hc

/-- The two model steps of the attempt together: the cheap `whnf_core` loop of `pe` answers `pe` itself, then
`reduce_proj` answers `none`, the state unchanged both times. -/
theorem skip_model {sn i pe hh cn us : Handle} (hwf : σ.store.WF) (hl : (σ.store.viewE? pe).isSome)
    (hfn : Red.appFnS σ.store pe = some hh) (hvh : σ.store.viewE? hh = some (.const cn us))
    (hls : ∃ n, σ.store.lsLen? us = some n)
    (hnr : ∀ cv mI rP isK rules, fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules))
    (hnc : ∀ cv a b c, fe.findV σ.store cn ≠ some (.ctorInfo cv a b c)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r [] pe σ = .ok (pe, σ) ∧
      reduceProjCoreHF2 fe sn i pe σ = .ok (none, σ) := by
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hl
  by_cases hap : ∃ a b, vp = .app a b
  · obtain ⟨a, b, rfl⟩ := hap
    exact ⟨loop_skip_app hvp hfn hvh hnr, rp_skip hwf hvp (fun _ h => nomatch h) hfn hvh hls hnc⟩
  · have hhe : hh = pe := by
      rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvp (fun a b he => hap ⟨a, b, he⟩)] at hfn
      exact (Option.some.inj hfn).symm
    subst hhe
    exact ⟨loop_skip_const hvh, rp_skip hwf hvh (fun _ h => nomatch h) hfn hvh hls hnc⟩

end Model

/-- The fuel word's test of the skip, `subq $2, 64(%r14); jb`: passed, there were two steps left. -/
theorem fuel_ge2 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 2#64 = false) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

/-- The fuel word counted down by two. -/
theorem fuel_sub2 {φ : Nat} (h2 : 2 ≤ φ) (h : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 2#64 = BitVec.ofNat 64 (φ - 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A record whose kind byte is not `CK_CTOR` (5) is not a constructor's. -/
theorem kind_ne_ctor {ws : List (BitVec 64)} {lim o : Nat} {ci : CInfoH}
    (hc : ConLecheX86.Prove.Env.CRecOK ws lim o ci) (hk : (BitVec.setWidth 8 (ws.getD o 0) == 5#8) = false) :
    ∀ cv a b c, ci ≠ .ctorInfo cv a b c := by
  intro cv a b c he
  subst he
  obtain ⟨-, -, -, -, hK, -⟩ := hc
  have : BitVec.setWidth 8 (ws.getD o 0) = 5#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at hK
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [this] at hk; exact absurd hk (by decide)

/-! ## The walk -/

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The walk from `whnf_core__pcs_walk`**: `rcx` = a live node `cur` of the spine whose head is `hh`. Every run
reaches what the continuation `hcont` gives at `whnf_core__pcs_head`, with `hh` in `rcx` and every other register
as at the start (the flags and the memory field free). The walk only reads the arena. -/
theorem pcs_walk {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (Q : SepProp) (hh : Handle) :
    ∀ (cur : Handle) (s : MachineData), s.regs.rcx.toBitVec.toNat = cur → (st.viewE? cur).isSome →
      Red.appFnS st cur = some hh → RdOK s.regs.r15.toBitVec (4 * img.us.length) →
      (∀ (v : UInt64) (fl : StatusFlags) (dm : DataMem), v.toBitVec.toNat = hh →
        ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__pcs_head")
          { s with regs := { s.regs with rcx := v }, status := fl, dmem := dm }
          (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q))) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__pcs_walk") s
        (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q)) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | _ cur ih =>
  intro s hcx hl hfn hB1 hcont
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨htag, hflc, h2, h3, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hcx1 : s.regs.rcx.toBitVec.toNat + 1 < img.us.length := by omega
  xrun hk stops ["whnf_core__pcs_walk", "whnf_core__pcs_head"]
  ·
    rename_i hb
    rw [hcx] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    have hhc : hh = cur := by
      rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvc hna] at hfn
      exact (Option.some.inj hfn).symm
    exact hcont s.regs.rcx _ s.dmem (by rw [hcx, hhc])
  ·
    rename_i hb
    rw [hcx] at hb
    obtain ⟨f, a, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvc
    obtain ⟨hw1, -⟩ := hflc
    have hw1' : img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hw1
    obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
    obtain ⟨-, -, -, -, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
    refine ih f hf _ ?_ hlf ?_ hB1 (fun v fl dm hv => hcont v fl dm hv)
    · show (BitVec.setWidth 64 (img.us.getD (s.regs.rcx.toBitVec.toNat + 1) 0#32)).toNat = f
      rw [hcx, hw1']
      exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
    · rw [← hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvc hf]

set_option maxHeartbeats 4000000 in
/-- **The rotated walk from `whnf_core__eps_walk_l`**: `rcx` = an application node `cur` (function child `f`) of the
spine whose head is `hh`. The loop's body loads `f` into `rcx` and tests its tag: an application goes round again at
`whnf_core__eps_walk_l`, any other node falls into `whnf_core__eps_head` (so `f` is the head). Every run reaches what the
continuation `hcont` gives at `whnf_core__eps_head`, with `hh` in `rcx` and every other register as at the start (the
flags and the memory field free). The walk only reads the arena. -/
theorem eps_walk_l {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (Q : SepProp) (hh : Handle) :
    ∀ (cur : Handle) (s : MachineData) (f a : Handle), s.regs.rcx.toBitVec.toNat = cur →
      st.viewE? cur = some (.app f a) →
      Red.appFnS st cur = some hh → RdOK s.regs.r15.toBitVec (4 * img.us.length) →
      (∀ (v : UInt64) (fl : StatusFlags) (dm : DataMem), v.toBitVec.toNat = hh →
        ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__eps_head")
          { s with regs := { s.regs with rcx := v }, status := fl, dmem := dm }
          (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q))) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__eps_walk_l") s
        (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q)) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | _ cur ih =>
  intro s f a hcx hvc hfn hB1 hcont
  obtain ⟨htag, hflc, h2, h3, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvc
  obtain ⟨hw1, -⟩ := hflc
  have hw1' : img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hw1
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, -, h2f, h3f, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hcxf : (BitVec.setWidth 64 (img.us.getD (s.regs.rcx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hcx, hw1']
    exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
  have hfn' : Red.appFnS st f = some hh := by
    rw [← hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvc hf]
  have hcf1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rcx.toBitVec.toNat + 1) 0#32)).toNat + 1 < img.us.length := by
    rw [hcxf]; omega
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hcx1 : s.regs.rcx.toBitVec.toNat + 1 < img.us.length := by omega
  xrun hk stops ["whnf_core__eps_walk_l", "whnf_core__eps_head"]
  ·
    rename_i hb
    rw [hcxf] at hb
    obtain ⟨f2, a2, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    exact ih f hf _ f2 a2 hcxf hvf hfn' hB1 (fun v fl dm hv => hcont v fl dm hv)
  ·
    rename_i hb
    rw [hcxf] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    have hhf : hh = f := by
      rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna] at hfn'
      exact (Option.some.inj hfn').symm
    exact hcont _ _ _ (by rw [hhf]; exact hcxf)

set_option maxHeartbeats 4000000 in
/-- **The walk from `whnf_core__eps_walk`**: `rcx` = a live node `cur` of the spine whose head is `hh`. The entry tests
`cur`'s tag once: any node other than an application is the head (`whnf_core__eps_head`); an application enters the
rotated loop `whnf_core__eps_walk_l` (`eps_walk_l`). Every run reaches what the continuation `hcont` gives at
`whnf_core__eps_head`, with `hh` in `rcx` and every other register as at the start (the flags and the memory field free).
The walk only reads the arena. -/
theorem eps_walk {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (Q : SepProp) (hh : Handle) :
    ∀ (cur : Handle) (s : MachineData), s.regs.rcx.toBitVec.toNat = cur → (st.viewE? cur).isSome →
      Red.appFnS st cur = some hh → RdOK s.regs.r15.toBitVec (4 * img.us.length) →
      (∀ (v : UInt64) (fl : StatusFlags) (dm : DataMem), v.toBitVec.toNat = hh →
        ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__eps_head")
          { s with regs := { s.regs with rcx := v }, status := fl, dmem := dm }
          (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q))) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__eps_walk") s
        (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q)) := by
  intro cur s hcx hl hfn hB1 hcont
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨htag, hflc, h2, h3, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hcx1 : s.regs.rcx.toBitVec.toNat + 1 < img.us.length := by omega
  xrun hk stops ["whnf_core__eps_walk_l", "whnf_core__eps_head"]
  ·
    rename_i hb
    rw [hcx] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    have hhc : hh = cur := by
      rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvc hna] at hfn
      exact (Option.some.inj hfn).symm
    exact hcont s.regs.rcx _ s.dmem (by rw [hcx, hhc])
  ·
    rename_i hb
    rw [hcx] at hb
    obtain ⟨f, a, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    exact eps_walk_l hk hok Q hh cur _ f a hcx hvc hfn hB1 (fun v fl dm hv => hcont v fl dm hv)

end ConLecheX86.Hand.Prove.F7.WcSkip
