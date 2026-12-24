import ConLecheX86.F2.Prove.F7.Field16.Fields

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField
open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

/-- A 32-bit store into the high half of a word. -/
theorem high_put (v : BitVec 64) (w : BitVec 32) :
    (BitVec.setWidth 32 (putW v 4 .W32 w)).toNat = (BitVec.setWidth 32 v).toNat ∧ BitVec.setWidth 32 (putW v 4 .W32 w >>> 32) = w := by
  have h2 := putW_read v (o := 4) (w := .W32) w (by decide)
  have h3 := fld_putW_below v (o := 4) (w := .W32) w (by decide) (lo := 0) (k := 32) (by decide)
  refine ⟨?_, h2⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  simpa [X86WP.Heap.fld] using h3

theorem lt32_of (r : BitVec 32) : (BitVec.setWidth 64 r).toNat < 2 ^ 32 := by
  rw [ProjField.zx32]; exact r.isLt

/-- The OR of the differences from one argument further down. -/
theorem dif_step {c : BitVec 64} {ua ub : BitVec 32} {u w : Nat} {xs ys : List Handle} {r : Nat}
    (h : BitVec.setWidth 32 c = 0#32 ↔ xs.drop (r + 1) = ys.drop (r + 1)) (ha : ua.toNat = u) (hb : ub.toNat = w) (e1 : xs.drop r = u :: xs.drop (r + 1))
    (e2 : ys.drop r = w :: ys.drop (r + 1)) :
    BitVec.setWidth 32 c ||| (ua - ub) = 0#32 ↔ xs.drop r = ys.drop r := by
  rw [or_sub, h, e1, e2,
    ← BitVec.toNat_inj, ha, hb, List.cons.injEq]
  exact And.comm

/-- The frame's facts do not speak of the frame's word. -/
theorem PreS.word [XHost] {V : KView} {n : Nat} {x : KArgs V PA} {t s : MachineData} {g : Sf V} (h : PreS V n x t g s) (w : BitVec 64) : PreS V n x t { g with fw := w } s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22⟩

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 8000000 in
/-- One structure on both sides: without an argument that differs it is not answered here; else its field is made and reduced. -/
theorem r_one {nm : Nat} (hnm : nm + 48 ≤ cStackSlack) (hmp : (mkProjK V nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (q : Pf) (g : Sf V) (f0 : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.one q g f0) := by
  xenter hk
  obtain ⟨hA, hσ, hfnd, hdi, h13, hlf, hd, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hsl : cStackSlack = 331776 := rfl
  have hf32 := hlf.lt32 hok.wf
  simp only [Handle] at hf32
  obtain ⟨hd0, L0, hh, hlh, -, -⟩ := spine_of_live hok.wf f0 hlf
  obtain ⟨v0, hv⟩ := Option.isSome_iff_exists.mp hlh
  obtain ⟨ve, hve⟩ := hfnd.2.2
  have hvp := hX.viewE? hve
  obtain ⟨hp2, -, hp6, hp8⟩ := ProjPair.Pair.proj_units hok hvp
  obtain ⟨hsn, -, -, hi64, -, hdn⟩ := ProjPair.proj_facts hok hvp
  obtain ⟨-, -, -, -, hvp32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvp
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hv2 : s.regs.r13.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hv6 : s.regs.r13.toBitVec.toNat + 6 < g.xi.img.us.length := by omega
  have hv7 : s.regs.r13.toBitVec.toNat + 7 < g.xi.img.us.length := by omega
  have hrsn : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = q.sn := by
    rw [h13, hp2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hri : (u64At g.xi.img.us (s.regs.r13.toBitVec.toNat + 6)).toNat = q.i := by
    rw [h13, hp6, BitVec.toNat_ofNat]; omega
  simp only [MemS, Fr]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i h0
    xcut (.old q g)
    · exact ⟨hP.same, by rw [hM, ite_eq_left (hfw.2.mp h0), hσ]⟩
    · simp only [MemS, Fr]; rw [kc_split, ← h15]; xsep hm
  rename_i h0
  have hxy : as.drop q.m ≠ bs.drop q.m := by
    intro e
    rw [hfw.2.mpr e, beq_self_eq_true] at h0
    cases h0
  rw [ite_eq_right hxy] at hM
  replace hM := hM.trans (show _ = tail (K x.fe n x.e) x.fe x.a.d x.e f0 f0 q.sn q.i (as.drop q.m) (bs.drop q.m) g.σ by rw [hσ])
  xcallK hmp with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨q.sn, q.i, f0⟩ : HNH)) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hrsn, hri, zx hdi hf32, hdn, hlf⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 p σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hl1⟩ := hres1
  have hr1' : s1.regs.rax.toBitVec.toNat = p := hr1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s) (hdf := hdf) (hk := hkept)
  have h132 := hl1.lt32 hrep1.1.wf
  simp only [Handle] at h132
  simp only [KAt]
  xrun hk
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨p, false, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hr1' h132, rfl, h12, hl1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφn
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hl2⟩ := hres2
  have hr2' : s2.regs.rax.toBitVec.toNat = w := hr2
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2 (s' := s) (hdf := hdf) (hk := hkept)
  have h232 := hl2.lt32 hrep2.1.wf
  simp only [Handle] at h232
  have hof := of_def (k := K x.fe n x.e) (d := x.a.d) hh hv hd hm1 hm2
  have hz1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = p := by rw [BitVec.toNat_setWidth, hr1']; omega
  have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = w := by rw [BitVec.toNat_setWidth, hr2']; omega
  simp only [KAt]
  xrun hk
  ·
    rename_i he
    have e : w = p := by rw [← hz1, ← hz2, he]
    subst e
    rw [ite_eq_left rfl] at hof
    xcut (.stuck q { g with σ := σ2, xi := x2, φ := φ2 })
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, hM.trans (tail_same_ask hof hxy)⟩
    · simp only [MemS, Fr]; xsep hm
  ·
    rename_i he
    have hwp : w ≠ p := by
      intro e
      rw [BitVec.eq_of_toNat_eq (hz1.trans (e.symm.trans hz2.symm)), beq_self_eq_true] at he
      cases he
    rw [ite_eq_right hwp] at hof
    xcut (.mask q { g with σ := σ2, xi := x2, φ := φ2 } w)
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, zx hr2' h232, zx hr2' h232, hl2, hM.trans (tail_same_mask hof hxy)⟩
    · simp only [MemS, Fr]; xsep hm

set_option maxHeartbeats 8000000 in
/-- Behind the last pair: the two structures are read, the first one's head is asked; two structures: the second one's too. -/
theorem heads_fg {nm N : Nat} (hSp : Spines V x ha hb as bs) (hds : DefStable V) (hdefn : ∀ ri rd m, (ProjFieldHead16.defC V ri rd m).Meets 0 (Kraken.Labels.label! "proj_field_def"))
    (hnm : nm + 48 ≤ cStackSlack) (hN : 2 ^ 19 + 1 < N) (hmp : (mkProjK V nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (q : Pf) (g : Sf V) (p1 q1 : Nat) {Q : MachineData → Prop} {s : MachineData}
    (hP : PreS V n x t g s) (hσ : g.σ = x.σ) (hfnd : Found V x q) (hc : Cond q ha hb as bs) (hcl : Closed2 V x) (hbx : s.regs.rbx.toBitVec.toNat = x.a.a + 2 ^ 32 * x.a.b)
    (h13 : s.regs.r13.toBitVec.toNat = q.vp) (hlow : (BitVec.setWidth 32 g.fw).toNat = as.length - q.m) (hdi : s.regs.rdi.toBitVec.toNat = p1) (hsi : s.regs.rsi.toBitVec.toNat = q1)
    (hDa : Down V x as q.m p1) (hDb : Down V x bs q.m q1) (h8 : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32 ↔ as.drop q.m = bs.drop q.m) :
    wpS (⸨prog|
      movl %r8d, 4(%rsp)
      movl 8(%r15,%rdi,4), %edi
      movl 8(%r15,%rsi,4), %ebp
      callq proj_field_def
      testl %eax, %eax
      je proj_field__old
      cmpl %ebp, %edi
      je proj_field__one
      movl %edi, %edx
      movl %ebp, %edi
      callq proj_field_def
      testl %eax, %eax
      je proj_field__old
      movl 8(%r15,%r13,4), %edi
      movq 24(%r15,%r13,4), %rsi
      callq st_mk_proj
      movl %eax, %edi
      shlq $32, %rax
      orq %rax, %rbp
      xorl %esi, %esi
      movq %r12, %rdx
      callq whnf_core
      movl %ebp, %edx
      shrq $32, %rbp
      cmpl %eax, %ebp
      je proj_field__old
      movl %eax, %ebp
      movl 8(%r15,%r13,4), %edi
      movq 24(%r15,%r13,4), %rsi
      callq st_mk_proj
      movl %eax, %r13d
      movl %eax, %edi
      xorl %esi, %esi
      movq %r12, %rdx
      callq whnf_core
      cmpl %eax, %r13d
      je proj_field__old
      movl %eax, %r13d
      cmpl %eax, %ebp
      jne proj_field__two
      cmpl $0, 4(%rsp)
      je proj_field__two
      jmp proj_field__mask⸩) Q (Out V K n x ha hb as bs R ra t N) s (Satisfies (MemS V x R ra t g s.regs.rsp.toBitVec)) := by
  unfold Out
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hwf : x.σ.store.WF := hσ ▸ hok.wf
  have hsl : cStackSlack = 331776 := rfl
  have hm1 : q.m - 1 + 1 = q.m := by have := hfnd.2.1; omega
  have hml : q.m - 1 < as.length := by have := hc.2.2.1; omega
  have hml' : q.m - 1 < bs.length := by rw [← hc.2.1]; exact hml
  obtain ⟨-, f0, -, hfa, hlp, -, hfu, -, hlf, hf32⟩ := (show Down V x as (q.m - 1 + 1) p1 by rw [hm1]; exact hDa).units hwf hml hX hok
  obtain ⟨-, g0, -, hgb, hlq, -, hgu, -, hlg, hg32⟩ := (show Down V x bs (q.m - 1 + 1) q1 by rw [hm1]; exact hDb).units hwf hml' hX hok
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hi1 : s.regs.rdi.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hdi]; exact hlp
  have hi2 : s.regs.rsi.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hsi]; exact hlq
  rw [← hdi] at hfu
  rw [← hsi] at hgu
  simp only [MemS, Fr]
  rw [kc_split, ← h15]
  xrun hk
  obtain ⟨hlow', hhigh⟩ := high_put g.fw (BitVec.setWidth 32 s.regs.r8.toBitVec)
  rw [hlow] at hlow'
  generalize putW g.fw 4 Width.W32 (BitVec.setWidth 32 s.regs.r8.toBitVec) = fw1 at hlow' hhigh ⊢
  generalize BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = rf at hfu ⊢
  generalize BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32) = rg at hgu ⊢
  have hfw : FwOK fw1 (as.length - q.m) (as.drop q.m) (bs.drop q.m) := ⟨hlow', by rw [hhigh]; exact h8⟩
  have hP' : PreS V n x t { g with fw := fw1 } s := hP.word fw1
  clear h8 hlow hlow' hhigh hi1 hi2 hB
  obtain ⟨hd0, L0, hh, hlh, -, -⟩ := spine_of_live hok.wf f0 hlf
  obtain ⟨v0, hv⟩ := Option.isSome_iff_exists.mp hlh
  obtain ⟨hd1, L1, hh', hlh', -, -⟩ := spine_of_live hok.wf g0 hlg
  obtain ⟨v1, hv'⟩ := Option.isSome_iff_exists.mp hlh'
  have hda : as.drop (q.m - 1) = f0 :: as.drop q.m := by
    rw [List.getElem?_eq_getElem hml] at hfa
    rw [List.drop_eq_getElem_cons hml, hm1, Option.some.inj hfa]
  have hdb : bs.drop (q.m - 1) = g0 :: bs.drop q.m := by
    rw [List.getElem?_eq_getElem hml'] at hgb
    rw [List.drop_eq_getElem_cons hml', hm1, Option.some.inj hgb]
  have hT : ¬ (f0 = g0 ∧ as.drop q.m = bs.drop q.m) → Mdl V K n x x.σ = headed (K x.fe n x.e) x.fe x.a.d x.e f0 g0 q.sn q.i (as.drop q.m) (bs.drop q.m) g.σ :=
    fun h => by rw [hσ]; exact field_tail hfnd.1 hSp.fa hSp.fb hSp.aa hSp.ab hc hcl.1 hcl.2 hda hdb h
  have hS : f0 = g0 → as.drop q.m = bs.drop q.m → Mdl V K n x x.σ = .ok (none, g.σ) := by
    intro e1 e2
    rw [hσ]
    exact field_same hfnd.1 hSp.fa hSp.fb hSp.aa hSp.ab hc hcl.1 hcl.2 hda (by rw [hdb, ← e1, ← e2])
  xcallK (hdefn ⟨rf⟩ s.regs.rdx fuelTop) with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨f0⟩ : ProjFieldHead.HeadA)) (frame := F1)
  case hmem =>
    simp only [KAt, ProjFieldHead16.headSig]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨⟨hfu, hlf⟩, rfl, rfl⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 b1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hdi1, hdx1⟩ := hres1
  have hr1' : s1.regs.rax.toBitVec.toNat = b1.toNat := hr1
  have hdi1' : s1.regs.rdi = ⟨rf⟩ := hdi1
  have hm1' : projFieldDefH x.fe f0 g.σ = .ok (b1, σ1) := hm1
  obtain rfl := ProjFieldHead.def_state hh hv hm1'
  have hP1 := hP'.step hrep1 hgeo1 hext1 hφ1 hpk1 (s' := s) (hdf := hdf) (hk := hkept)
  have hbz : ∀ {r : BitVec 64} {b : Bool}, r.toNat = b.toNat → (BitVec.setWidth 32 r = 0#32 ↔ b = false) := by
    intro r b h
    cases b with
    | false => exact ⟨fun _ => rfl, fun _ => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h]; rfl)⟩
    | true =>
      refine ⟨fun e => ?_, fun e => by cases e⟩
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_setWidth, h] at this
      exact absurd this (by decide)
  have hz : ∀ {r r' : BitVec 64} {a b : Nat}, r.toNat = a → a < 2 ^ 32 → r'.toNat = b → b < 2 ^ 32 → (BitVec.setWidth 32 r = BitVec.setWidth 32 r' ↔ a = b) := by
    intro r r' a b h1 h1' h2 h2'
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1, h2] at this
      omega
    · intro e
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1, h2, e])
  have hsw : g.σ.store.WF := hok.wf
  simp only [KAt, ProjFieldHead16.headSig]
  xrun hk stops (cutsF V K n x ha hb as bs R ra t)
  ·
    rename_i h0
    obtain rfl := (hbz hr1').mp h0
    xcut (.old q { g with fw := fw1, xi := x1, φ := φ1 })
    · refine ⟨hP1.same, ?_⟩
      by_cases e : f0 = g0 ∧ as.drop q.m = bs.drop q.m
      · exact hS e.1 e.2
      · exact (hT e).trans (headed_undef hh hv hh' hv' hm1')
    · simp only [MemS, Fr]; xsep hm
    · exact Nat.lt_trans (by decide : 3 < 2 ^ 19 + 1) hN
  ·
    rename_i h0 h2
    have hb1 : b1 = true := by
      cases b1 with
      | true => rfl
      | false => rw [(hbz hr1').mpr rfl, beq_self_eq_true] at h0; cases h0
    subst hb1
    rw [hdi1'] at h2
    have e := (hz hfu hf32 hgu hg32).mp h2
    subst e
    xcut (.one q { g with fw := fw1, xi := x1, φ := φ1 } f0)
    · refine ⟨⟨hP1.same, hc, hfw, hbx⟩, hσ, hfnd, ?_, h13, hlf, hm1', ?_⟩
      · show s1.regs.rdi.toBitVec.toNat = f0
        rw [hdi1']; exact hfu
      · by_cases e : as.drop q.m = bs.drop q.m
        · rw [ite_eq_left e]; exact (hS rfl e).trans (by rw [hσ])
        · rw [ite_eq_right e]; exact ((hT fun h => e h.2).trans (headed_yes hm1')).trans (by rw [hσ])
    · simp only [MemS, Fr]; xsep hm
    · exact hN
  rename_i h0 h2
  have hb1 : b1 = true := by
    cases b1 with
    | true => rfl
    | false => rw [(hbz hr1').mpr rfl, beq_self_eq_true] at h0; cases h0
  subst hb1
  rw [hdi1'] at h2 ⊢
  have hne : f0 ≠ g0 := by
    intro e
    rw [(hz hfu hf32 hgu hg32).mpr e, beq_self_eq_true] at h2
    cases h2
  have hT' := hT fun h => hne h.1
  clear hT hS h2 h0
  xcallK (hdefn ⟨BitVec.setWidth 64 (BitVec.setWidth 32 rg)⟩ ⟨BitVec.setWidth 64 (BitVec.setWidth 32 rf)⟩ fuelTop) with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 g.σ φ1 (⟨g0⟩ : ProjFieldHead.HeadA)) (frame := F2)
  case hmem =>
    simp only [KAt, ProjFieldHead16.headSig]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨⟨zx hgu hg32, hlg⟩, rfl, rfl⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφt
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 b2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hdi2, hdx2⟩ := hres2
  have hr2' : s2.regs.rax.toBitVec.toNat = b2.toNat := hr2
  have hdx2' : s2.regs.rdx = ⟨BitVec.setWidth 64 (BitVec.setWidth 32 rf)⟩ := hdx2
  have hm2' : projFieldDefH x.fe g0 g.σ = .ok (b2, σ2) := hm2
  obtain rfl := ProjFieldHead.def_state hh' hv' hm2'
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2 (s' := s) (hdf := hdf) (hk := hkept)
  simp only [KAt, ProjFieldHead16.headSig]
  xstep 2
  ·
    rename_i h0
    obtain rfl := (hbz hr2').mp h0
    xcut (.old q { g with fw := fw1, xi := x2, φ := φ2 })
    · exact ⟨hP2.same, hT'.trans (headed_no hm2')⟩
    · simp only [MemS, Fr]; xsep hm
    · exact Nat.lt_trans (by decide : 3 < 2 ^ 19 + 1) hN
  rename_i h0
  have hb2 : b2 = true := by
    cases b2 with
    | true => rfl
    | false => rw [(hbz hr2').mpr rfl, beq_self_eq_true] at h0; cases h0
  subst hb2
  refine wk_mem (P' := MemS V x R ra t { g with fw := fw1, xi := x2, φ := φ2 } s.regs.rsp.toBitVec) ?_ (field_f V K hk n x ha hb as bs R ra t hds hnm (Nat.lt_of_succ_lt hN) hmp hwc q { g with fw := fw1, xi := x2, φ := φ2 } f0 g0 hd0 hd1 v0 v1
    ⟨hP2.same, hc, hfw, hbx⟩ ?_ hlg ?_ hlf h13 hfnd hh hv hm1' hh' hv' hm2' hne (hT'.trans (headed_yes hm2')))
  · simp only [MemS, Fr]; xent
  · exact hgu
  · show s2.regs.rdx.toBitVec.toNat = f0
    rw [hdx2']; exact zx hfu hf32

set_option maxHeartbeats 8000000 in
/-- One step along the two spines; behind the last pair the two structures. -/
theorem r_args {nm : Nat} (hSp : Spines V x ha hb as bs) (hds : DefStable V) (hdefn : ∀ ri rd m, (ProjFieldHead16.defC V ri rd m).Meets 0 (Kraken.Labels.label! "proj_field_def"))
    (hnm : nm + 48 ≤ cStackSlack) (hmp : (mkProjK V nm).Meets 0 (Kraken.Labels.label! "st_mk_proj")) (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (q : Pf) (g : Sf V) (r a b : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.args q g r a b) := by
  xenter hk
  obtain ⟨hP, hσ, hfnd, ⟨hc, hcl⟩, hr1, hrl, hbx, h13, hlow, hdi, hsi, h10, hDa, hDb, h8, hcnt⟩ := hpre
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hwf : x.σ.store.WF := hσ ▸ hok.wf
  have hc4 := hc.2.2.2
  have hrb : q.m + (r + 1) ≤ bs.length := by rw [← hc.2.1]; exact hrl
  obtain ⟨p1, u, hDp, hu, hlp, hpu, -, huu, -, hu32⟩ := (show Down V x as (q.m + r + 1) a from hDa).units hwf (by omega) hX hok
  obtain ⟨q1, w, hDq, hw, hlq, hqu, -, hwu, -, hw32⟩ := (show Down V x bs (q.m + r + 1) b from hDb).units hwf (by omega) hX hok
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  rw [← hdi] at hlp hpu huu
  rw [← hsi] at hlq hqu hwu
  have hi1 : s.regs.rdi.toBitVec.toNat + 1 < g.xi.img.us.length := by omega
  have hi2 : s.regs.rsi.toBitVec.toNat + 1 < g.xi.img.us.length := by omega
  have e1 : (as.drop q.m).drop r = u :: (as.drop q.m).drop (r + 1) := by
    have hl : q.m + r < as.length := by omega
    rw [List.getElem?_eq_getElem hl] at hu
    rw [List.drop_drop, List.drop_drop, List.drop_eq_getElem_cons hl, Option.some.inj hu]; rfl
  have e2 : (bs.drop q.m).drop r = w :: (bs.drop q.m).drop (r + 1) := by
    have hl : q.m + r < bs.length := by omega
    rw [List.getElem?_eq_getElem hl] at hw
    rw [List.drop_drop, List.drop_drop, List.drop_eq_getElem_cons hl, Option.some.inj hw]; rfl
  simp only [MemS, Fr]
  rw [kc_split, ← h15]
  xstep 8
  ·
    rename_i hz
    have hr0 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [show s.regs.r10.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [h10, h]; rfl), beq_self_eq_true] at hz
        cases hz
      · exact h
    have hsub : (s.regs.r10.toBitVec - 1#64).toNat = r := by
      rw [BitVec.toNat_sub, h10, BitVec.toNat_ofNat]; omega
    xcut (.args q g r p1 q1)
    · exact ⟨hP.same, hσ, hfnd, ⟨hc, hcl⟩, hr0, by omega, hbx, h13, hlow, hpu, hqu, hsub, hDp, hDq, lt32_of _, dif_step hcnt huu hwu e1 e2⟩
    · simp only [MemS, Fr]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 20 + r < 2 ^ 20 + (r + 1)
      omega
  rename_i hz
  have hr0 : r = 0 := by
    have := congrArg BitVec.toNat hz
    rw [h10, BitVec.toNat_ofNat] at this; omega
  subst hr0
  have h80 := dif_step (xs := as.drop q.m) (ys := bs.drop q.m) (r := 0) hcnt huu hwu e1 e2
  rw [List.drop_zero, List.drop_zero] at h80
  refine wk_mem (P' := MemS V x R ra t g s.regs.rsp.toBitVec) ?_ (heads_fg V K hk n x ha hb as bs R ra t hSp hds hdefn hnm ?_ hmp hwc q g p1 q1 hP.same hσ hfnd hc hcl hbx h13 hlow hpu hqu hDp hDq ?_)
  · simp only [MemS, Fr]; rw [kc_split, ← h15]; xent
  · show 2 ^ 19 + 1 < 2 ^ 20 + (0 + 1)
    omega
  · refine Iff.trans ?_ h80
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

end Regions

end ConLecheX86.F2.Prove.F7.ProjField16
