import ConLecheX86.Hand.Prove.F7.WcSkip
import ConLecheX86.F2.Prove.F7.WcR4Base
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.Prove.F7.WcLoopAux
import ConLecheX86.Prove.F7.WcR1EAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcFaNp

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

/-! ## The frame at the start of the loop -/

/-- The locals' 64 bytes as the frame's locals, any values. -/
theorem locs64 (b : BitVec 64) : memRegion (b + 16#64) 64 = ∃∗ l : ConLecheX86.Prove.F7.WhnfCore.Loc, ConLecheX86.Prove.F7.WhnfCore.LocCells b l := by
  rw [ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 56 64 rfl (by decide), ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 48 56 rfl (by decide),
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 40 48 rfl (by decide), ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 32 40 rfl (by decide),
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 24 32 rfl (by decide), ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 16 24 rfl (by decide),
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.split8 _ 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_eight (b + 16#64), memRegion_eight (b + 24#64), memRegion_eight (b + 32#64), memRegion_eight (b + 40#64), memRegion_eight (b + 48#64),
    memRegion_eight (b + 56#64), memRegion_eight (b + 64#64), memRegion_eight (b + 72#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, ConLecheX86.Prove.F7.WhnfCore.LocCells, sepConj_assoc]
  ext h
  simp only [holds_sepExists_iff]
  constructor
  · rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, hh⟩
    exact ⟨⟨v8, v7, v6, v5, v4, v3, v2, v1⟩, hh⟩
  · rintro ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8⟩, hh⟩
    exact ⟨v8, v7, v6, v5, v4, v3, v2, v1, hh⟩

/-- **The frame at the start**: no key, and the count is the 0 that the text writes. -/
theorem fr_start (ra : Int64) (t : MachineData) (d : Nat) (c : Bool) (l : ConLecheX86.Prove.F7.WhnfCore.Loc) :
    ConLecheX86.Prove.F7.WhnfCore.Saved ra t ∗ (ConLecheX86.Prove.F7.WhnfCore.fb t ↦₆₄ BitVec.ofNat 64 d) ∗
      ((ConLecheX86.Prove.F7.WhnfCore.fb t + 8#64) ↦₆₄ BitVec.ofNat 64 c.toNat) ∗ ConLecheX86.Prove.F7.WhnfCore.LocCells (ConLecheX86.Prove.F7.WhnfCore.fb t) l ∗
      ((ConLecheX86.Prove.F7.WhnfCore.fb t + 80#64) ↦₆₄ 0#64) ∗ ConLecheX86.Prove.F7.WhnfCore.PendAt (ConLecheX86.Prove.F7.WhnfCore.pk t []) [] ⊢
    ConLecheX86.F2.Prove.F7.WhnfCore.Fr 4 ra t d c l [] :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ConLecheX86.F2.Prove.F7.WhnfCore.cnt_start c _)))))

/-! ## The model -/

section Model

variable {L : WcL} {K : EnvV → Nat → Bool → KnotH} {fe : EnvV} {e : Bool} {d : Nat} {σ : RState}

/-- The cheap `whnfCore` of a projection whose scrutinee's spine head is a constant that is neither a constructor
nor a recursor: the projection itself, the state unchanged. -/
theorem proj_model
    (hKC : ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
      startL L fe e (K fe f e) d c i)
    {f : Nat} {hh sn ix pe ph cn us : Handle} (hwf : σ.store.WF)
    (hvh : σ.store.viewE? hh = some (.proj sn ix pe)) (hpl : (σ.store.viewE? pe).isSome)
    (hfp : Red.appFnS σ.store pe = some ph) (hvp : σ.store.viewE? ph = some (.const cn us))
    (hls : ∃ n, σ.store.lsLen? us = some n)
    (hnr : ∀ cv mI rP isK rules, fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules))
    (hnc : ∀ cv a b c, fe.findV σ.store cn ≠ some (.ctorInfo cv a b c)) :
    (K fe (f + 2) e).whnfCore true d hh σ = .ok (hh, σ) := by
  obtain ⟨vp, hvpe⟩ := Option.isSome_iff_exists.1 hpl
  obtain ⟨hw1, hr1⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.skip_model (L := L.at (ConLecheX86.Link.Head.coreTurns vp)) (fe := fe) (e := e)
    (k := K fe f e) (d := d) (c := true) (m := 4611686018427387903) (sn := sn)
    (i := ix) hwf hpl hfp hvp hls hnr hnc
  have hw1' : (K fe (f + 1) e).whnfCore true d pe σ = .ok (pe, σ) := by
    rw [hKC, start_eq hvpe, ConLecheX86.Prove.F7.WhnfCore.fuel_succ]; exact hw1
  rw [hKC, start_eq hvh, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, ProjAux.proj_cheap_none hvh rfl hw1' hr1, finH_nil]
  rfl

/-- The cheap `whnfCore` of an application whose spine's head is such a projection: the application itself, the
state unchanged. -/
theorem app_model
    (hKC : ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
      startL L fe e (K fe f e) d c i)
    {f : Nat} {i a0 b0 hh sn ix pe ph cn us : Handle} (hwf : σ.store.WF)
    (hvi : σ.store.viewE? i = some (.app a0 b0)) (hfh : Red.appFnS σ.store i = some hh)
    (hvh : σ.store.viewE? hh = some (.proj sn ix pe)) (hpl : (σ.store.viewE? pe).isSome)
    (hfp : Red.appFnS σ.store pe = some ph) (hvp : σ.store.viewE? ph = some (.const cn us))
    (hls : ∃ n, σ.store.lsLen? us = some n)
    (hnr : ∀ cv mI rP isK rules, fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules))
    (hnc : ∀ cv a b c, fe.findV σ.store cn ≠ some (.ctorInfo cv a b c)) :
    (K fe (f + 3) e).whnfCore true d i σ = .ok (i, σ) := by
  obtain ⟨args, hargs⟩ := ConLecheX86.Hand.Prove.F7.WcSkip.args_some hwf i [] (by rw [hvi]; rfl)
  have hv := proj_model (L := L) (K := K) (fe := fe) (e := e) (d := d) hKC (f := f) hwf hvh hpl hfp hvp hls hnr hnc
  have hsame := same_h fe e (K fe (f + 2) e) d σ i hh (.proj sn ix pe) args hwf hfh hargs hvh rfl
    (fun ty b h => nomatch h)
  rw [hKC, start_eq hvi, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, ns_loop hvi hfh hvh rfl, ns_miss rfl,
    nsBody_call (ConLecheX86.F2.Prove.F7.IotaRec.appArgsArr_run hargs) hv, nlRest_same hsame,
    show pushKey (!true && !(i == i)) i [] = [] by simp [pushKey], finH_nil]
  rfl

end Model

/-- The fuel word's test of the exit, `subq $4, 64(%r14); jb`: passed, there were four steps left. -/
theorem fuel_ge4 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 4#64 = false) (h2 : φ < 2 ^ 64) : 4 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

/-- The fuel word counted down by four. -/
theorem fuel_sub4 {φ : Nat} (h4 : 4 ≤ φ) (h : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 4#64 = BitVec.ofNat 64 (φ - 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The walk -/

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The rotated walk from `whnf_core__fa_np_walk_l`**: `rcx` = an application node `cur` (function child `f`) of the
spine whose head is `hh`. The loop's body loads `f` into `rcx` and tests its tag: an application goes round again at
`whnf_core__fa_np_walk_l`, any other node falls into `whnf_core__fa_np_head` (so `f` is the head). Every run reaches what the
continuation `hcont` gives at `whnf_core__fa_np_head`, with `hh` in `rcx` and every other register as at the start (the
flags and the memory field free). The walk only reads the arena. -/
theorem fa_np_walk_l {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (Q : SepProp) (hh : Handle) :
    ∀ (cur : Handle) (s : MachineData) (f a : Handle), s.regs.rcx.toBitVec.toNat = cur →
      st.viewE? cur = some (.app f a) →
      Red.appFnS st cur = some hh → RdOK s.regs.r15.toBitVec (4 * img.us.length) →
      (∀ (v : UInt64) (fl : StatusFlags) (dm : DataMem), v.toBitVec.toNat = hh →
        ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__fa_np_head")
          { s with regs := { s.regs with rcx := v }, status := fl, dmem := dm }
          (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q))) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__fa_np_walk_l") s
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
  xrun hk stops ["whnf_core__fa_np_walk_l", "whnf_core__fa_np_head"]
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
/-- **The walk from `whnf_core__fa_np_walk`**: `rcx` = a live node `cur` of the spine whose head is `hh`. The entry tests
`cur`'s tag once: any node other than an application is the head (`whnf_core__fa_np_head`); an application enters the
rotated loop `whnf_core__fa_np_walk_l` (`fa_np_walk_l`). Every run reaches what the continuation `hcont` gives at
`whnf_core__fa_np_head`, with `hh` in `rcx` and every other register as at the start (the flags and the memory field free).
The walk only reads the arena. -/
theorem fa_np_walk {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (Q : SepProp) (hh : Handle) :
    ∀ (cur : Handle) (s : MachineData), s.regs.rcx.toBitVec.toNat = cur → (st.viewE? cur).isSome →
      Red.appFnS st cur = some hh → RdOK s.regs.r15.toBitVec (4 * img.us.length) →
      (∀ (v : UInt64) (fl : StatusFlags) (dm : DataMem), v.toBitVec.toNat = hh →
        ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__fa_np_head")
          { s with regs := { s.regs with rcx := v }, status := fl, dmem := dm }
          (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q))) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__fa_np_walk") s
        (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ Q)) := by
  intro cur s hcx hl hfn hB1 hcont
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨htag, hflc, h2, h3, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  refine exit_runs (fun m0 hm0 => ?_)
  xgoto hk hm0
  have hcx1 : s.regs.rcx.toBitVec.toNat + 1 < img.us.length := by omega
  xrun hk stops ["whnf_core__fa_np_walk_l", "whnf_core__fa_np_head"]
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
    exact fa_np_walk_l hk hok Q hh cur _ f a hcx hvc hfn hB1 (fun v fl dm hv => hcont v fl dm hv)

end ConLecheX86.Hand.Prove.F7.WcFaNp
