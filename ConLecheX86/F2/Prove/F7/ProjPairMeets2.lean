import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.ProjPair
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.QuickDefeq
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace Proj

def b0 : Program := ⸨prog|
lazy_delta_proj:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %r13
    movq %rsi, 0(%rsp)
    movq %rdx, %rbx
    movq %rcx, %rbp
    movq %r8, %r12⸩

def b1 : Program := ⸨prog|
lazy_delta_proj__iter:
    subq $1, 64(%r14)
    jb cl_exhausted
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq lazy_delta_step
    testl %eax, %eax
    jne lazy_delta_proj__stop
    movl %edx, %ebx
    shrq $32, %rdx
    movq %rdx, %rbp
    jmp lazy_delta_proj__iter⸩

def b2 : Program := ⸨prog|
lazy_delta_proj__stop:
    cmpl $1, %eax
    je lazy_delta_proj__out
    movq %r13, %rdi
    movq 0(%rsp), %rsi
    movq %rbx, %rdx
    movq %r12, %rcx
    callq reduce_proj
    testq %rax, %rax
    je lazy_delta_proj__plain
    movq %rax, 8(%rsp)
    movq %r13, %rdi
    movq 0(%rsp), %rsi
    movq %rbp, %rdx
    movq %r12, %rcx
    callq reduce_proj
    testq %rax, %rax
    je lazy_delta_proj__plain
    movq 8(%rsp), %rdi
    movq %rax, %rsi
    movq %r12, %rdx
    callq defeq
    jmp lazy_delta_proj__out⸩

def b3 : Program := ⸨prog|
lazy_delta_proj__plain:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq⸩

def b4 : Program := ⸨prog|
lazy_delta_proj__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.lazy_delta_proj := by rfl

end Proj

section ProjProof

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

namespace Proj

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {n : Nat}
    (x : KArgs V PArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K UW n x R ra t).Region ((Loop.projUC V K UW n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hla, hlb, hdn⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hka, hxacc, harea⟩ := hacc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hka
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 56 8 (by omega))
  have hrr : X86WP.RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; omega)).1
    simpa using this
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hsl : cStackSlack = 1048576 := rfl
  delta KnotWords LimitCell at hmem ⊢
  rw [← h14] at hmem ⊢
  xrun hk
  ·
    xend
    rw [← sepConj_assoc] at hm
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf hkept hm
  rename_i hg
  have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsl] at hlo; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  have hsplit : memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 56#64) 56 ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - 56 - x.lo.toNat) := by
    rw [← hsp, memRegion_split_below h56]
  rw [hsplit]
  xrun hk
  have hsi' : x.a.i < 2 ^ 64 := hsi ▸ s.regs.rsi.toBitVec.isLt
  have hspt : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  xcut (.iter ⟨x.σ, x.x, x.φ, defeqLoopFuel, x.a.a, x.a.b⟩)
  · delta IterPre; dsimp only
    refine ⟨by rw [hspt], h14', h15', hdf, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15, hφn, hφt, hlo,
      by rw [← hspt]; exact hg', by rw [← hspt]; exact hal, by rw [← hspt]; exact harea, hka, hsi', hdi, hr8, hdx,
      hcx, hrep, KGeom.refl _, Store.Ext.refl _, hla, hlb, hdn, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, ?_, rfl⟩
    rw [← fuelTop_eq_loop]; exact hφt
  · simp only [FuelCell, TowerCell] at hm
    delta IterMem KCells
    dsimp only
    rw [← h14, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    have hiv : BitVec.ofNat 64 x.a.i = s.regs.rsi.toBitVec :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hsi, Nat.mod_eq_of_lt hsi'])
    have hlen : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by bv_omega
    rw [hiv, hlen]
    xnormt
    xsep hm
  · exact Nat.lt_of_le_of_lt hφt (by delta fuelTop; omega)

set_option maxHeartbeats 8000000 in
theorem r_iter {k : Nat} (hk : XInfixAt code k) {n : Nat} (hc : ProjCallees V K UW n)
    (x : KArgs V PArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) :
    (cuts V K UW n x R ra t).Region ((Loop.projUC V K UW n).Outcome 0 x R ra t) (.iter g) := by
  xenter hk
  obtain ⟨hsp, h14', h15', hdf, hkept, h14, h15, hφn, hφt, hlo, hlim, hal, harea, hka, hi64, h13, h12, hbx, hbp,
    hrep, hgeom, hext, hla, hlb, hdn, hφx, hext_pk, hφm, hmdl⟩ := hpre
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14
  have hB : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15
  have hsl : cStackSlack = 1048576 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsub : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp]; rw [hsl] at hlo; bv_omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by rw [hsl] at hlo; omega)
  rw [← hsp] at hsr hsw
  obtain ⟨⟨hwS, -, -, -, -⟩, -, -, -, -⟩ := id hka
  have hr64 : X86WP.WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [hS]; exact hwS.sub 64 8 (by omega)
  have hr64' : X86WP.RdOK (s.regs.r14.toBitVec + 64#64) 8 := X86WP.RdOK.of_wr hr64
  have hg64 : g.φ < 2 ^ 64 := by delta fuelTop at hφt; omega
  delta IterMem KCells at hmem ⊢
  rw [← hS] at hmem ⊢
  xrun hk
  ·
    xend
    simp only [← sepConj_assoc] at hm
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf hkept hm
  rename_i hf
  have hφ1 : 1 ≤ g.φ := by
    rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hg64] at hf
    exact hf
  have hfuel : BitVec.ofNat 64 g.φ - 1#64 = BitVec.ofNat 64 (g.φ - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg64,
      Nat.mod_eq_of_lt (by omega : g.φ - 1 < 2 ^ 64)]
    omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsub]; omega
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsl] at hlo; bv_omega
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by rw [hsl] at hlo; omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    exact this
  rw [hfuel]
  refine wpS_callK V (by xtgt) hc.step ⟨x.S, x.B, x.fe, g.x, g.σ, g.φ - 1, x.e, x.lo, x.lim, ⟨g.a, g.b, x.a.d⟩⟩
    (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
      (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗ R)
    ?_ hS hB ⟨hbx, hbp, h12, hla, hlb⟩ hrep (show g.φ - 1 ≤ n by omega)
    (show g.φ - 1 ≤ fuelTop by omega) hlo ?_ (hka.of_geom hgeom) trivial harea8 hal0 hdf
    ?_ ?_
  · delta KAt KCells KnotWords LimitCell FuelCell TowerCell
    rw [← hS]
    xent
  · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsub]; rw [hsl] at hlo; omega
  · intro s' v σ' x' φ' hq hres hrep' hgeom' hext' hφ' hext'_pk
    dsimp only at hq hres hφ' hrep' hgeom' hext'
    delta KAt KCells KnotWords LimitCell FuelCell TowerCell
    dsimp only
    have hwf' := hrep'.1.wf
    obtain ⟨m', hm'⟩ : ∃ m', g.m = m' + 1 := ⟨g.m - 1, by omega⟩
    have hgeo2 := hgeom.trans hgeom'
    have hext2 := hext.trans hext'
    have hext2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk
    have hφ2 : φ' ≤ x.φ := by omega
    have ht8 : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := harea.2.1
    have hdn' : (σ'.store.decodeN x.a.sn).isSome := by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hdn
      rw [ConLecheX86.Link.decodeN_ext hext' he]; rfl
    xrun hk
    ·
      rename_i hz _ _
      rcases step_cases v with ⟨a', b', rfl⟩ | rfl | hv
      · obtain ⟨hax, hdx', ha', hb', hla', hlb'⟩ := hres
        have hdx2 : s'.regs.rdx.toBitVec.toNat = a' + b' * 2 ^ 32 := hdx'
        xcut (.iter ⟨σ', x', φ', m', a', b'⟩)
        · delta IterPre; dsimp only
          refine ⟨hsp, h14', h15', rfl, hkept, h14, h15, hφn, hφt, hlo, hlim, hal, harea, hka, hi64, h13, h12,
            lo_half hdx2 ha', hi_half hdx2 ha', hrep', hgeo2, hext2, hla', hlb', hdn', hφ2, hext2_pk, by omega, ?_⟩
          rw [hmdl, hm']; exact ldp_cont hq
        · delta IterMem KCells; dsimp only
          xsep hm
        · show φ' < g.φ; omega
      · exfalso
        have hax : s'.regs.rax.toBitVec.toNat = 1 := hres
        rw [lo32_eq hax (by decide)] at hz; exact absurd hz (by decide)
      · exfalso
        rcases hv with rfl | rfl
        · have hax : s'.regs.rax.toBitVec.toNat = 2 := hres
          rw [lo32_eq hax (by decide)] at hz; exact absurd hz (by decide)
        · have hax : s'.regs.rax.toBitVec.toNat = 3 := hres
          rw [lo32_eq hax (by decide)] at hz; exact absurd hz (by decide)
    ·
      rename_i _ hnz hn1
      rcases step_cases v with ⟨a', b', rfl⟩ | rfl | hv
      · exfalso
        have hax : s'.regs.rax.toBitVec.toNat = 0 := hres.1
        rw [lo32_eq hax (by decide)] at hnz; exact absurd hnz (by decide)
      · exfalso
        have hax : s'.regs.rax.toBitVec.toNat = 1 := hres
        rw [lo32_eq hax (by decide)] at hn1; exact absurd hn1 (by decide)
      have hla₁ := LiveE.ext hext' hla
      have hlb₁ := LiveE.ext hext' hlb
      refine wpS_callK V (by xtgt) hc.rp ⟨x.S, x.B, x.fe, x', σ', φ', x.e, x.lo, x.lim, ⟨x.a.sn, x.a.i, g.a, x.a.d⟩⟩
        (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
          (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗ R)
        ?_ hS hB ⟨h13, toNat_ofNat64 hi64, hbx, h12, hdn', hla₁⟩ hrep' (show φ' ≤ n by omega)
        (show φ' ≤ fuelTop by omega) hlo ?_ (hka.of_geom hgeo2) trivial harea8 hal0 rfl ?_ ?_
      · delta KAt KCells KnotWords LimitCell FuelCell TowerCell
        xent
      · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
        rw [hsub]; rw [hsl] at hlo; omega
      · intro s₁ v₁ σ₁ x₁ φ₁ hq₁ hres₁ hrep₁ hgeo₁ hext₁ hφ₁ hext₁_pk
        dsimp only at hq₁ hres₁ hφ₁ hrep₁ hgeo₁ hext₁
        delta KAt KCells KnotWords LimitCell FuelCell TowerCell
        dsimp only
        have hgeo3 := hgeo2.trans hgeo₁
        have hext3 := hext2.trans hext₁
        have hext3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext₁ hext2_pk hext₁_pk
        have hla₂ := LiveE.ext hext₁ hla₁
        have hlb₂ := LiveE.ext hext₁ hlb₁
        have hdn₂ : (σ₁.store.decodeN x.a.sn).isSome := by
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hdn'
          rw [ConLecheX86.Link.decodeN_ext hext₁ he]; rfl
        xrun hk
        ·
          rename_i _ hnz
          rcases v₁ with _ | h₁
          · exfalso
            have hax : s₁.regs.rax.toBitVec.toNat = 0 := hres₁
            rw [show s₁.regs.rax.toBitVec = 0#64 from BitVec.eq_of_toNat_eq (by rw [hax]; rfl)] at hnz
            exact absurd hnz (by decide)
          have hax₁ : s₁.regs.rax.toBitVec.toNat = h₁ := hres₁.1
          have hl₁ : LiveE σ₁.store h₁ := hres₁.2
          refine wpS_callK V (by xtgt) hc.rp
            ⟨x.S, x.B, x.fe, x₁, σ₁, φ₁, x.e, x.lo, x.lim, ⟨x.a.sn, x.a.i, g.b, x.a.d⟩⟩
            (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s₁.regs.rax.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
              (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗ R)
            ?_ hS hB ⟨h13, toNat_ofNat64 hi64, hbp, h12, hdn₂, hlb₂⟩ hrep₁ (show φ₁ ≤ n by omega)
            (show φ₁ ≤ fuelTop by omega) hlo ?_ (hka.of_geom hgeo3) trivial harea8 hal0 rfl ?_ ?_
          · delta KAt KCells KnotWords LimitCell FuelCell TowerCell
            xent
          · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
            rw [hsub]; rw [hsl] at hlo; omega
          · intro s₂ v₂ σ₂ x₂ φ₂ hq₂ hres₂ hrep₂ hgeo₂ hext₂ hφ₂ hext₂_pk
            dsimp only at hq₂ hres₂ hφ₂ hrep₂ hgeo₂ hext₂
            delta KAt KCells KnotWords LimitCell FuelCell TowerCell
            dsimp only
            have hgeo4 := hgeo3.trans hgeo₂
            have hext4 := hext3.trans hext₂
            have hext4_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext₂ hext3_pk hext₂_pk
            have hla₃ := LiveE.ext hext₂ hla₂
            have hlb₃ := LiveE.ext hext₂ hlb₂
            have hl₁' := LiveE.ext hext₂ hl₁
            xrun hk
            ·
              rename_i _ hnz₂
              rcases v₂ with _ | h₂
              · exfalso
                have hax : s₂.regs.rax.toBitVec.toNat = 0 := hres₂
                rw [show s₂.regs.rax.toBitVec = 0#64 from BitVec.eq_of_toNat_eq (by rw [hax]; rfl)] at hnz₂
                exact absurd hnz₂ (by decide)
              have hax₂ : s₂.regs.rax.toBitVec.toNat = h₂ := hres₂.1
              have hl₂ : LiveE σ₂.store h₂ := hres₂.2
              refine wpS_callK V (by xtgt) hc.defeq
                ⟨x.S, x.B, x.fe, x₂, σ₂, φ₂, x.e, x.lo, x.lim, ⟨h₁, h₂, x.a.d⟩⟩
                (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s₁.regs.rax.toBitVec) ∗
                  memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                  (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗ R)
                ?_ hS hB ⟨hax₁, hax₂, h12, hl₁', hl₂⟩ hrep₂ (show φ₂ ≤ n by omega)
                (show φ₂ ≤ fuelTop by omega) hlo ?_ (hka.of_geom hgeo4) trivial harea8 hal0 rfl ?_ ?_
              · delta KAt KCells KnotWords LimitCell FuelCell TowerCell
                xent
              · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
                rw [hsub]; rw [hsl] at hlo; omega
              · intro s₃ v₃ σ₃ x₃ φ₃ hq₃ hres₃ hrep₃ hgeo₃ hext₃ hφ₃ hext₃_pk
                dsimp only at hq₃ hres₃ hφ₃ hrep₃ hgeo₃ hext₃
                delta KAt KCells KnotWords LimitCell FuelCell TowerCell
                dsimp only
                have hM : mdl V K UW n x defeqLoopFuel x.a.a x.a.b x.σ = .ok (v₃, σ₃) := by
                  rw [hmdl, hm']; exact (ldp_stop hq hv).trans ((tail_some_some hq₁ hq₂).trans hq₃)
                xrun hk
                xend
                exact p_ret2 V K UW v₃ σ₃ x₃ φ₃ hsp (by rw [hsl] at hlo; omega) ht8
                  (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hsp]; bv_omega) rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩
                  hkept hM hres₃
                  hrep₃ (hgeo4.trans hgeo₃) (hext4.trans hext₃) (by omega)
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext₃ hext4_pk hext₃_pk) hm
              · intro ra' a' s' hgu hm'
                exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb
                  (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))))
            ·
              rename_i _ hz₂
              rcases v₂ with _ | h₂
              case some =>
                exfalso
                have hax : s₂.regs.rax.toBitVec.toNat = h₂ := hres₂.1
                have : (1 : Nat) ≤ (h₂ : Nat) := live_pos hrep₂.1.wf hres₂.2
                have h0 : s₂.regs.rax.toBitVec.toNat = 0 := by rw [hz₂]; rfl
                omega
              refine wpS_callK V (by xtgt) hc.defeq
                ⟨x.S, x.B, x.fe, x₂, σ₂, φ₂, x.e, x.lo, x.lim, ⟨g.a, g.b, x.a.d⟩⟩
                (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
                  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s₁.regs.rax.toBitVec) ∗
                  memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                  (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗ R)
                ?_ hS hB ⟨hbx, hbp, h12, hla₃, hlb₃⟩ hrep₂ (show φ₂ ≤ n by omega)
                (show φ₂ ≤ fuelTop by omega) hlo ?_ (hka.of_geom hgeo4) trivial harea8 hal0 rfl ?_ ?_
              · delta KAt KCells KnotWords LimitCell FuelCell TowerCell
                xent
              · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
                rw [hsub]; rw [hsl] at hlo; omega
              · intro s₃ v₃ σ₃ x₃ φ₃ hq₃ hres₃ hrep₃ hgeo₃ hext₃ hφ₃ hext₃_pk
                dsimp only at hq₃ hres₃ hφ₃ hrep₃ hgeo₃ hext₃
                delta KAt KCells KnotWords LimitCell FuelCell TowerCell
                dsimp only
                have hM : mdl V K UW n x defeqLoopFuel x.a.a x.a.b x.σ = .ok (v₃, σ₃) := by
                  rw [hmdl, hm']; exact (ldp_stop hq hv).trans ((tail_some_none hq₁ hq₂).trans hq₃)
                xrun hk
                xend
                exact p_ret2 V K UW v₃ σ₃ x₃ φ₃ hsp (by rw [hsl] at hlo; omega) ht8
                  (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hsp]; bv_omega) rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩
                  hkept hM hres₃
                  hrep₃ (hgeo4.trans hgeo₃) (hext4.trans hext₃) (by omega)
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext₃ hext4_pk hext₃_pk) hm
              · intro ra' a' s' hgu hm'
                exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb
                  (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))))
          · intro ra' a' s' hgu hm'
            exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb (any_absorb
              (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))))
        ·
          rename_i _ hz
          rcases v₁ with _ | h₁
          case some =>
            exfalso
            have hax : s₁.regs.rax.toBitVec.toNat = h₁ := hres₁.1
            have : (1 : Nat) ≤ (h₁ : Nat) := live_pos hrep₁.1.wf hres₁.2
            have h0 : s₁.regs.rax.toBitVec.toNat = 0 := by rw [hz]; rfl
            omega
          refine wpS_callK V (by xtgt) hc.defeq
            ⟨x.S, x.B, x.fe, x₁, σ₁, φ₁, x.e, x.lo, x.lim, ⟨g.a, g.b, x.a.d⟩⟩
            (F := ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
              (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗ R)
            ?_ hS hB ⟨hbx, hbp, h12, hla₂, hlb₂⟩ hrep₁ (show φ₁ ≤ n by omega)
            (show φ₁ ≤ fuelTop by omega) hlo ?_ (hka.of_geom hgeo3) trivial harea8 hal0 rfl ?_ ?_
          · delta KAt KCells KnotWords LimitCell FuelCell TowerCell
            xent
          · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
            rw [hsub]; rw [hsl] at hlo; omega
          · intro s₂ v₂ σ₂ x₂ φ₂ hq₂ hres₂ hrep₂ hgeo₂ hext₂ hφ₂ hext₂_pk
            dsimp only at hq₂ hres₂ hφ₂ hrep₂ hgeo₂ hext₂
            delta KAt KCells KnotWords LimitCell FuelCell TowerCell
            dsimp only
            xrun hk
            xend
            exact p_ret V K UW v₂ σ₂ x₂ φ₂ hsp (by rw [hsl] at hlo; omega) ht8
              (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hsp]; bv_omega) rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩
              hkept (hmdl.trans (by rw [hm']; exact (ldp_stop hq hv).trans ((tail_none hq₁).trans hq₂))) hres₂
              hrep₂ (hgeo3.trans hgeo₂) (hext3.trans hext₂) (by omega)
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext₂ hext3_pk hext₂_pk) hm
          · intro ra' a' s' hgu hm'
            exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb (any_absorb
              (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))))
      · intro ra' a' s' hgu hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb (any_absorb
          (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))))
    ·
      rename_i _ hnz hone
      rcases step_cases v with ⟨a', b', rfl⟩ | rfl | hv
      · exfalso
        have hax : s'.regs.rax.toBitVec.toNat = 0 := hres.1
        rw [lo32_eq hax (by decide)] at hnz; exact absurd hnz (by decide)
      · have hax : s'.regs.rax.toBitVec.toNat = 1 := hres
        xend
        refine p_ret V K UW true σ' x' φ' hsp (by rw [hsl] at hlo; omega) ht8 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩
          hkept ?_ hax hrep' hgeo2 hext2 hφ2 hext2_pk hm
        · show s.regs.rsp.toBitVec + 64#64 = _; rw [hsp]; bv_omega
        · rw [hmdl, hm']; exact ldp_eq hq
      · exfalso
        rcases hv with rfl | rfl
        · have hax : s'.regs.rax.toBitVec.toNat = 2 := hres
          rw [lo32_eq hax (by decide)] at hone; exact absurd hone (by decide)
        · have hax : s'.regs.rax.toBitVec.toNat = 3 := hres
          rw [lo32_eq hax (by decide)] at hone; exact absurd hone (by decide)
  · intro ra' a' s' hgu hm'
    exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb (any_absorb
      (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))))

/-- **`lazy_delta_proj` meets its contract** on the hand-written blocks, relative to its three callees. -/
theorem lazy_delta_proj_meets_code {k : Nat} (hk : XInfixAt code k) {n : Nat} (hc : ProjCallees V K UW n) :
    (Loop.projUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K UW n x R ra t).runs_label
    (fun | .entry => r_entry V K UW hk x R ra t | .iter g => r_iter V K UW hk hc x R ra t g) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end Proj

theorem lazy_delta_proj_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lazy_delta_proj k) {n : Nat}
    (hstep : (Loop.stepUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_step"))
    (hrp : (rpC V K n).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hdefeq : (ConLecheX86.F2.Prove.F7.defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (Loop.projUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj") :=
  Proj.lazy_delta_proj_meets_code V K UW (Proj.code_eq_text ▸ hk) ⟨hstep, hrp, hdefeq⟩

end ProjProof

end ConLecheX86.F2.Prove.F7.ProjPair
