import ConLecheX86.F2.Prove.Lvl.Nf.TopRun
import ConLecheX86.F2.Prove.Lvl.Nf.GoState
import ConLecheX86.F2.Prove.Lvl.Nf.Below
import ConLecheX86.F2.Prove.Lvl.Nf.GoRun
import ConLecheX86.F2.Prove.Lvl.Nf.Get
import ConLecheX86.F2.Prove.Lvl.Nf.Have
import ConLecheX86.F2.Prove.Lvl.Nf.Side
import ConLecheX86.F2.Prove.Lvl.Nf.Add
import ConLecheX86.F2.Prove.Lvl.Nf.Ins

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf.Top

variable [XHost]

inductive Cut | entry | out | none

def cuts (x : Flat.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_nf" | .out => "lvl_nf__out" | .none => "lvl_nf__none"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false
    | .out => fun s => At0 t s ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (nfCode x.l x.m)
    | .none => fun s => At0 t s ∧ nfCode x.l x.m = 0
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Flat.Cells x t.regs.rsp.toBitVec ∗ R)
    | _ => fun _ => Satisfies (OM x (fp t) (Sav (fp t) ra t ∗ R))
  meas | .entry => fun _ => 2 | .out => fun _ => 0 | .none => fun _ => 1

/-- Where the entry's block goes on, and where a jump out of it goes. -/
abbrev Nxt (k : Nat) (x : Flat.Args) (R : SepProp) (ra : Int64) (t s : MachineData) : Prop :=
  Runs (Host.addrOf (k + List.length b_entry)) s ((cuts x R ra t).Tgt ((FormC.formC FormC.nfNeed nfCode).Outcome 0 x R ra t) 2)

abbrev Jmp (x : Flat.Args) (R : SepProp) (ra : Int64) (t : MachineData) (a : Int64) (s : MachineData) : Prop :=
  Runs a s ((cuts x R ra t).Tgt ((FormC.formC FormC.nfNeed nfCode).Outcome 0 x R ra t) 2)

section
variable {k : Nat} (hk : XInfixAt code k) (x : Flat.Args) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

/-- There is no form. -/
theorem r_none : (cuts x R ra t).Region ((FormC.formC FormC.nfNeed nfCode).Outcome 0 x R ra t) .none := by
  xenter hk
  obtain ⟨hs, hn⟩ := hpre
  xrun hk
  xcut .out
  · exact ⟨⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩, by rw [hn]⟩
  · exact hm

/-- The end. -/
theorem r_out (hE : TEnv x t) : (cuts x R ra t).Region ((FormC.formC FormC.nfNeed nfCode).Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hs, hax⟩ := hpre
  have hW := hE.wr
  have hF := hE.fp_toNat
  have hroom := hE.room
  rw [← hs.sp] at hW
  have hdf := hs.df
  unfold OM Sav
  rw [← hs.sp]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨?_, hs.df, ⟨rfl, rfl, rfl, rfl, hs.r14, hs.r15⟩, sysv_ret_mem (by decide) ?_⟩, Kept.intro, hax⟩
  · show s.regs.rsp.toBitVec + 241136#64 = _
    rw [hs.sp]; unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · refine Satisfies.mono (entails_trans (mem_back hE R ra) (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
    unfold OM Sav
    rw [← hs.sp]
    xsep hm

/-- Behind the second comparison. -/
theorem fourth (hE : TEnv x t) {s : MachineData} {f : Fr} {a b : BitVec 64} {y z : Bool} (hs : At0 t s) (hl : FrLen f) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 (1 + z.toNat))
    (hn : nfCode x.l x.m = 4 + y.toNat + 2 * z.toNat) :
    wpS (⸨prog|
      testl %eax, %eax
      je lvl_nf__none
      movl 300(%rbp), %ecx
      leal 1(%rcx,%rax,2), %eax⸩) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies (BM x (fp t) f (BitVec.ofNat 32 (1 + y.toNat)) a b (Sav (fp t) ra t ∗ R))) := by
  have hr := (RdOK.of_wr hE.frame.wr)
  have hF := hE.frame.top
  have hbp := hs.rbp
  have h300 : RdOK (s.regs.rbp.toBitVec + 300#64) 4 := hr.within (by rw [hbp, show fp t + 300#64 - fp t = 300#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  unfold BM FrM Own Nxt Jmp
  rw [← hbp]
  have h32 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by rw [hax]; cases z <;> rfl
  xrun hk
  xcut .out
  · refine ⟨⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩, ?_⟩
    rw [hn, hax]
    cases y <;> cases z <;> rfl
  · refine Satisfies.mono (BM_OM hl (BitVec.ofNat 32 (1 + y.toNat)) a b _) ?_
    unfold BM FrM Own
    rw [← hbp]; xsep hm

theorem to_none {s : MachineData} {f : Fr} {v : BitVec 32} {a b : BitVec 64} {rest : Program} (hs : At0 t s) (hl : FrLen f) (h0 : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32)
    (hn : nfCode x.l x.m = 0) :
    wpS (⸨prog|
      testl %eax, %eax
      je lvl_nf__none⸩ ++ rest) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies (BM x (fp t) f v a b (Sav (fp t) ra t ∗ R))) := by
  unfold Nxt Jmp
  simp only [List.cons_append, List.nil_append]
  xrun hk
  xcut .none
  · exact ⟨⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩, hn⟩
  · exact Satisfies.mono (BM_OM hl v a b _) hm

/-- Behind the first comparison. -/
theorem third (hE : TEnv x t) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) {s : MachineData} {f : Fr} {v : BitVec 32} {p q : Nat × Nat} {n : Nat} {y : Bool} (hs : At0 t s)
    (hl : FrLen f) (hp : p.1 ≤ p.2) (hp2 : p.2 ≤ 5200) (hq : q.1 ≤ q.2) (hq2 : q.2 ≤ 5200) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 (1 + y.toNat))
    (hbx : s.regs.rbx.toBitVec = At (fp t + 33096#64) q.1) (h12 : s.regs.r12.toBitVec = At (fp t + 33096#64) q.2) (h13 : s.regs.r13.toBitVec.toNat = n)
    (hn : nfCode x.l x.m = match belowL (pcs f.W p.1 (p.2 - p.1)) (pcs f.W q.1 (q.2 - q.1)) n with | none => 0 | some (z, _) => 4 + y.toNat + 2 * z.toNat) :
    wpS (⸨prog|
      testl %eax, %eax
      je lvl_nf__none
      movl %eax, 300(%rbp)
      movq %rbx, %rdi
      movq %r12, %rsi
      movq 312(%rbp), %rdx
      movq 320(%rbp), %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl 300(%rbp), %ecx
      leal 1(%rcx,%rax,2), %eax⸩) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies (BM x (fp t) f v (At (fp t + 33096#64) p.1) (At (fp t + 33096#64) p.2) (Sav (fp t) ra t ∗ R))) := by
  have hr := hE.frame.wr
  have hF := hE.frame.top
  have hbp := hs.rbp
  have h300 : WrOK (s.regs.rbp.toBitVec + 300#64) 4 := hr.within (by rw [hbp, show fp t + 300#64 - fp t = 300#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have h312 : RdOK (s.regs.rbp.toBitVec + 312#64) 16 := (RdOK.of_wr hr).within (by rw [hbp, show fp t + 312#64 - fp t = 312#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have h32 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by rw [hax]; cases y <;> rfl
  have hv : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (1 + y.toNat) := by rw [hax]; cases y <;> rfl
  unfold BM FrM Own
  rw [← hbp]
  xrun hk
  rw [hv]
  refine wpS_conseq (fun m hm => ?_) (call_below hE hbe (f := f) (p := q) (q := p) (n := n) (v := BitVec.ofNat 32 (1 + y.toNat)) (a := At (fp t + 33096#64) p.1) (b := At (fp t + 33096#64) p.2)
    (K := Sav (fp t) ra t ∗ R) ⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩ hl hq hq2 hp hp2 ?_ ?_ ?_ ?_ h13 ?_)
  · unfold BM FrM Own
    rw [← hbp]; xsep hm
  · exact hbx
  · exact h12
  · show At (s.regs.rbp.toBitVec + 33096#64) p.1 = _; rw [hbp]
  · show At (s.regs.rbp.toBitVec + 33096#64) p.2 = _; rw [hbp]
  intro s' _ hr' hs'
  cases hb : belowL (pcs f.W p.1 (p.2 - p.1)) (pcs f.W q.1 (q.2 - q.1)) n with
  | none =>
    rw [hb] at hr' hn
    exact to_none hk x R ra t hs' hl (by rw [show _ = _ from hr']; rfl) hn
  | some r =>
    obtain ⟨z, b'⟩ := r
    rw [hb] at hr' hn
    exact fourth hk x R ra t hE hs' hl hr'.1 hn

theorem to_none' {s : MachineData} {f : Fr} {v : BitVec 32} {a b : BitVec 64} {rest : Program} (hs : At0 t s) (hl : FrLen f) (h0 : s.regs.rax.toBitVec = 0#64)
    (hn : nfCode x.l x.m = 0) :
    wpS (⸨prog|
      testq %rax, %rax
      je lvl_nf__none⸩ ++ rest) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies (BM x (fp t) f v a b (Sav (fp t) ra t ∗ R))) := by
  unfold Nxt Jmp
  simp only [List.cons_append, List.nil_append]
  xrun hk
  xcut .none
  · exact ⟨⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩, hn⟩
  · exact Satisfies.mono (BM_OM hl v a b _) hm

/-- Behind the second list. -/
theorem second (hE : TEnv x t) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) {s : MachineData} {f : Fr} {v : BitVec 32} {p q : Nat × Nat} {σ : St} (hs : At0 t s)
    (hst : StOK x.st f 1000 σ) (hp : p.1 ≤ p.2) (hp2 : p.2 ≤ σ.pool.length) (hq : q.1 ≤ q.2) (hq2 : q.2 ≤ σ.pool.length) (hax : s.regs.rax.toBitVec = At (fp t + 33096#64) q.1)
    (hdx : s.regs.rdx.toBitVec = At (fp t + 33096#64) q.2) (h13 : s.regs.r13.toBitVec.toNat = σ.b)
    (hn : nfCode x.l x.m = match belowL (σ.slice q.1 q.2) (σ.slice p.1 p.2) σ.b with
      | none => 0
      | some (y, b) => match belowL (σ.slice p.1 p.2) (σ.slice q.1 q.2) b with | none => 0 | some (z, _) => 4 + y.toNat + 2 * z.toNat) :
    wpS (⸨prog|
      testq %rax, %rax
      je lvl_nf__none
      movq %rax, %rbx
      movq %rdx, %r12
      movq 312(%rbp), %rdi
      movq 320(%rbp), %rsi
      movq %rbx, %rdx
      movq %r12, %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl %eax, 300(%rbp)
      movq %rbx, %rdi
      movq %r12, %rsi
      movq 312(%rbp), %rdx
      movq 320(%rbp), %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl 300(%rbp), %ecx
      leal 1(%rcx,%rax,2), %eax⸩) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies (BM x (fp t) f v (At (fp t + 33096#64) p.1) (At (fp t + 33096#64) p.2) (Sav (fp t) ra t ∗ R))) := by
  have hr := hE.frame.wr
  have hF := hE.frame.top
  have hbp := hs.rbp
  have hl := hst.lens
  have hroom := hst.room
  have h312 : RdOK (s.regs.rbp.toBitVec + 312#64) 16 := (RdOK.of_wr hr).within (by rw [hbp, show fp t + 312#64 - fp t = 312#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hPt : (fp t + 33096#64).toNat = (fp t).toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have h0 : (s.regs.rax.toBitVec == 0#64) = false := by
    rw [beq_eq_false_iff_ne, hax]; exact At_ne_zero (by lia) (by lia) (by lia)
  rw [slice_pcs hst hp hp2, slice_pcs hst hq hq2] at hn
  unfold BM FrM Own
  rw [← hbp]
  xrun hk
  refine wpS_conseq (fun m hm => ?_) (call_below hE hbe (f := f) (p := p) (q := q) (n := σ.b) (v := v) (a := At (fp t + 33096#64) p.1) (b := At (fp t + 33096#64) p.2)
    (K := Sav (fp t) ra t ∗ R) ⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩ hl hp (by lia) hq (by lia) ?_ ?_ hax hdx h13 ?_)
  · unfold BM FrM Own
    rw [← hbp]; xsep hm
  · show At (s.regs.rbp.toBitVec + 33096#64) p.1 = _; rw [hbp]
  · show At (s.regs.rbp.toBitVec + 33096#64) p.2 = _; rw [hbp]
  intro s' h12 hr' hs'
  cases hb : belowL (pcs f.W q.1 (q.2 - q.1)) (pcs f.W p.1 (p.2 - p.1)) σ.b with
  | none =>
    rw [hb] at hr' hn
    exact to_none hk x R ra t hs' hl (by rw [show _ = _ from hr']; rfl) hn
  | some r =>
    obtain ⟨y, b'⟩ := r
    rw [hb] at hr' hn
    exact third hk x R ra t hE hbe hs' hl hp (by lia) hq (by lia) hr'.1 hax ((congrArg UInt64.toBitVec h12).trans hdx) hr'.2 hn

/-- Behind the first list. -/
theorem first (hE : TEnv x t) (hgo : goC.Meets (Kraken.Labels.label! "lvl_nf_go")) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) {s : MachineData} {f : Fr} {v : BitVec 32}
    {a b : BitVec 64} {p : Nat × Nat} {σ : St} (hs : At0 t s) (hv : v.toNat = x.v) (hst : StOK x.st f 1000 σ) (hok : Ok σ) (hp : p.1 ≤ p.2) (hp2 : p.2 ≤ σ.pool.length)
    (hax : s.regs.rax.toBitVec = At (fp t + 33096#64) p.1) (hdx : s.regs.rdx.toBitVec = At (fp t + 33096#64) p.2) (h12 : s.regs.r12.toBitVec = At (fp t + 33096#64) σ.pool.length)
    (h13 : s.regs.r13.toBitVec.toNat = σ.b)
    (hn : nfCode x.l x.m = match go 1000 x.m σ with
      | none => 0
      | some (q, σ₂) => match belowL (σ₂.slice q.1 q.2) (σ₂.slice p.1 p.2) σ₂.b with
        | none => 0
        | some (y, b) => match belowL (σ₂.slice p.1 p.2) (σ₂.slice q.1 q.2) b with | none => 0 | some (z, _) => 4 + y.toNat + 2 * z.toNat) :
    wpS (⸨prog|
      testq %rax, %rax
      je lvl_nf__none
      movq %rax, 312(%rbp)
      movq %rdx, 320(%rbp)
      movl 300(%rbp), %edi
      callq lvl_nf_go
      testq %rax, %rax
      je lvl_nf__none
      movq %rax, %rbx
      movq %rdx, %r12
      movq 312(%rbp), %rdi
      movq 320(%rbp), %rsi
      movq %rbx, %rdx
      movq %r12, %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl %eax, 300(%rbp)
      movq %rbx, %rdi
      movq %r12, %rsi
      movq 312(%rbp), %rdx
      movq 320(%rbp), %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl 300(%rbp), %ecx
      leal 1(%rcx,%rax,2), %eax⸩) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies (BM x (fp t) f v a b (Sav (fp t) ra t ∗ R))) := by
  have hr := hE.frame.wr
  have hF := hE.frame.top
  have hbp := hs.rbp
  have hroom := hst.room
  have h312 : WrOK (s.regs.rbp.toBitVec + 312#64) 16 := hr.within (by rw [hbp, show fp t + 312#64 - fp t = 312#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have h300 : RdOK (s.regs.rbp.toBitVec + 300#64) 4 := (RdOK.of_wr hr).within (by rw [hbp, show fp t + 300#64 - fp t = 300#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hPt : (fp t + 33096#64).toNat = (fp t).toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have h0 : (s.regs.rax.toBitVec == 0#64) = false := by
    rw [beq_eq_false_iff_ne, hax]; exact At_ne_zero (by lia) (by lia) (by lia)
  unfold BM FrM Own
  rw [← hbp]
  xrun hk
  refine wpS_conseq (fun m hm => ?_) (call_go hE hgo (f := f) (σ := σ) (h := x.v) (l := x.m) (v := v) (a := At (fp t + 33096#64) p.1) (b := At (fp t + 33096#64) p.2)
    (K := Sav (fp t) ra t ∗ R) ⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩ ?_ hE.dm h12 h13 hst hok ?_)
  · unfold BM FrM Own
    rw [← hax, ← hdx, ← hbp]; xsep hm
  · show (BitVec.setWidth 64 v).toNat = x.v
    rw [BitVec.toNat_setWidth, hv, ← hv]; have := v.isLt; lia
  intro f' s' hl hr' hs'
  cases hg : go 1000 x.m σ with
  | none =>
    rw [hg] at hr' hn
    exact to_none' hk x R ra t hs' hl hr' hn
  | some r =>
    obtain ⟨q, σ₂⟩ := r
    rw [hg] at hr' hn
    obtain ⟨⟨g1, g2⟩, -, g3, g4⟩ := hr'
    have hw := go_ok 1000 hok hg
    exact second hk x R ra t hE hbe hs' g4 hp (Nat.le_trans hp2 hw.ext.pool.length_le) hw.le hw.inn g1 g2 g3 hn

/-- Behind the zero words. -/
theorem opened (hE : TEnv x t) (hgo : goC.Meets (Kraken.Labels.label! "lvl_nf_go")) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) {s : MachineData} {T : List (BitVec 32)}
    {W : List (BitVec 64)} {a b : BitVec 64} (hdi : s.regs.rdi.toBitVec.toNat = x.u) (hsi : s.regs.rsi.toBitVec.toNat = x.v) (hs : At0 t s) (hT : T.length = 8192) (hW : W.length = 26000) :
    wpS (⸨prog|
      movl $1000, 288(%rbp)
      movl $1000, 292(%rbp)
      movl $0, 296(%rbp)
      movl %esi, 300(%rbp)
      leaq 241056(%rbp), %rax
      movq %rax, 304(%rbp)
      leaq 33096(%rbp), %r12
      movl $4194304, %r13d
      callq lvl_nf_go
      testq %rax, %rax
      je lvl_nf__none
      movq %rax, 312(%rbp)
      movq %rdx, 320(%rbp)
      movl 300(%rbp), %edi
      callq lvl_nf_go
      testq %rax, %rax
      je lvl_nf__none
      movq %rax, %rbx
      movq %rdx, %r12
      movq 312(%rbp), %rdi
      movq 320(%rbp), %rsi
      movq %rbx, %rdx
      movq %r12, %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl %eax, 300(%rbp)
      movq %rbx, %rdi
      movq %r12, %rsi
      movq 312(%rbp), %rdx
      movq 320(%rbp), %rcx
      callq lvl_nf_below
      testl %eax, %eax
      je lvl_nf__none
      movl 300(%rbp), %ecx
      leal 1(%rcx,%rax,2), %eax⸩) (Nxt k x R ra t) (Jmp x R ra t) s (Satisfies ((fp t ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ ((fp t + 32#64) ↦₆₄* List.replicate 32 0#64) ∗ (memRegion (fp t + 288#64) 4 ∗
      memRegion (fp t + 292#64) 4 ∗ memRegion (fp t + 296#64) 4 ∗ memRegion (fp t + 300#64) 4 ∗ memRegion (fp t + 304#64) 8 ∗ X86WP.Heap.pointsToWords32 (fp t + 328#64) T ∗
      ((fp t + 33096#64) ↦₆₄* W) ∗ ((fp t + 312#64) ↦₆₄ a) ∗ ((fp t + 320#64) ↦₆₄ b) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ (Sav (fp t) ra t ∗ R)))) := by
  have hr := hE.frame.wr
  have hF := hE.frame.top
  have hbp := hs.rbp
  have h288 : WrOK (s.regs.rbp.toBitVec + 288#64) 24 := hr.within (by rw [hbp, show fp t + 288#64 - fp t = 288#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hv32 : x.v < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL hE.dm
    have := (ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hE.wf hE.ar hent).1
    have := hE.wf.cap_le; have := hE.ar.len; lia
  obtain ⟨Z, hZ⟩ : ∃ Z, List.replicate 32 0#64 = Z := ⟨_, rfl⟩
  rw [← hbp, hZ]
  xrun hk
  refine wpS_conseq (fun m hm => ?_) (call_go hE hgo (f := f0 T W) (σ := St.init) (h := x.u) (l := x.l) (v := BitVec.setWidth 32 s.regs.rsi.toBitVec) (a := a) (b := b)
    (K := Sav (fp t) ra t ∗ R) ⟨hs.sp, hs.rbp, hs.r14, hs.r15, hs.df⟩ hdi hE.dl ?_ rfl (st_init x.st hT hW) Ok.init ?_)
  · unfold BM FrM Own Limits Tab f0
    rw [← hbp, hZ]; xsep hm
  · show s.regs.rbp.toBitVec + 33096#64 = At (fp t + 33096#64) 0
    rw [hbp]; unfold At; exact (BitVec.add_zero _).symm
  intro f' s' hl hr' hs'
  cases hg : go 1000 x.l St.init with
  | none =>
    rw [hg] at hr'
    exact to_none' hk x R ra t hs' hl hr' (by unfold nfCode; rw [hg])
  | some r =>
    obtain ⟨p, σ₁⟩ := r
    rw [hg] at hr'
    obtain ⟨⟨g1, g2⟩, g5, g3, g4⟩ := hr'
    have hw := go_ok 1000 Ok.init hg
    exact first hk x R ra t hE hgo hbe hs' (by rw [BitVec.toNat_setWidth, hsi]; lia) g4 hw.ok hw.le hw.inn g1 g2 g5 g3 (by unfold nfCode; rw [hg]; rfl)

set_option maxHeartbeats 2000000 in
/-- The entry. -/
theorem r_entry (hE : TEnv x t) (hgo : goC.Meets (Kraken.Labels.label! "lvl_nf_go")) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) :
    (cuts x R ra t).Region ((FormC.formC FormC.nfNeed nfCode).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf⟩ := hpre
  have hW := hE.wr
  have hF := hE.fp_toNat
  have hroom := hE.room
  have hFW := hE.frame.wr
  have hFt := hE.frame.top
  have hsp : fp t = s.regs.rsp.toBitVec - 241128#64 := by rw [hregs]; rfl
  have hWs : WrOK (s.regs.rsp.toBitVec - 32#64) 32 := hW.within (by rw [hsp, show s.regs.rsp.toBitVec - 32#64 - (s.regs.rsp.toBitVec - 241128#64) = 241096#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  unfold Flat.Cells
  rw [hE.parts, show fp t + 241096#64 = s.regs.rsp.toBitVec - 32#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fp t + 241104#64 = s.regs.rsp.toBitVec - 24#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show fp t + 241112#64 = s.regs.rsp.toBitVec - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fp t + 241120#64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xstep 7
  refine wpS_conseq (M' := Satisfies (((∃∗ T : List (BitVec 32), ⌜T.length = 8192⌝ ∗ X86WP.Heap.pointsToWords32 (fp t + 328#64) T) ∗
      (∃∗ W : List (BitVec 64), ⌜W.length = 26000⌝ ∗ ((fp t + 33096#64) ↦₆₄* W)) ∗ (memRegion (fp t + 312#64) 8 ∗ memRegion (fp t + 320#64) 8 ∗ memRegion (fp t) 32 ∗
      memRegion (fp t + 32#64) 256 ∗ memRegion (fp t + 288#64) 4 ∗ memRegion (fp t + 292#64) 4 ∗ memRegion (fp t + 296#64) 4 ∗ memRegion (fp t + 300#64) 4 ∗ memRegion (fp t + 304#64) 8 ∗
      X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ (Sav (fp t) ra t ∗ R))))) (fun m hm => ?_) ?_
  · refine Satisfies.mono ?_ hm
    refine entails_trans ?_ (entails_trans (sepConj_mono_left (Q := X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ (Sav (fp t) ra t ∗ R)) (frame_open (fp t))) (by xent))
    unfold Sav
    rw [show fp t + 241096#64 = s.regs.rsp.toBitVec - 32#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fp t + 241104#64 = s.regs.rsp.toBitVec - 24#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show fp t + 241112#64 = s.regs.rsp.toBitVec - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fp t + 241120#64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show fp t + 241128#64 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hregs]
    xent
  refine wpS_open2 (fun T W hT hW' => ?_)
  refine wpS_conseq (M' := Satisfies (memRegion (fp t + 312#64) 8 ∗ (memRegion (fp t + 320#64) 8 ∗ memRegion (fp t) 32 ∗ memRegion (fp t + 32#64) 256 ∗ memRegion (fp t + 288#64) 4 ∗
      memRegion (fp t + 292#64) 4 ∗ memRegion (fp t + 296#64) 4 ∗ memRegion (fp t + 300#64) 4 ∗ memRegion (fp t + 304#64) 8 ∗ X86WP.Heap.pointsToWords32 (fp t + 328#64) T ∗
      ((fp t + 33096#64) ↦₆₄* W) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ (Sav (fp t) ra t ∗ R))))
    (fun m hm => Satisfies.mono (by xent) hm) (wpS_open8 (fun a => ?_))
  refine wpS_conseq (M' := Satisfies (memRegion (fp t + 320#64) 8 ∗ (memRegion (fp t) 32 ∗ memRegion (fp t + 32#64) 256 ∗ memRegion (fp t + 288#64) 4 ∗
      memRegion (fp t + 292#64) 4 ∗ memRegion (fp t + 296#64) 4 ∗ memRegion (fp t + 300#64) 4 ∗ memRegion (fp t + 304#64) 8 ∗ X86WP.Heap.pointsToWords32 (fp t + 328#64) T ∗
      ((fp t + 33096#64) ↦₆₄* W) ∗ ((fp t + 312#64) ↦₆₄ a) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ (Sav (fp t) ra t ∗ R))))
    (fun m hm => Satisfies.mono (by xent) hm) (wpS_open8 (fun b => ?_))
  refine wpS_conseq (M' := Satisfies (memRegion (fp t) 32 ∗ memRegion (fp t + 32#64) 256 ∗ (memRegion (fp t + 288#64) 4 ∗
      memRegion (fp t + 292#64) 4 ∗ memRegion (fp t + 296#64) 4 ∗ memRegion (fp t + 300#64) 4 ∗ memRegion (fp t + 304#64) 8 ∗ X86WP.Heap.pointsToWords32 (fp t + 328#64) T ∗
      ((fp t + 33096#64) ↦₆₄* W) ∗ ((fp t + 312#64) ↦₆₄ a) ∗ ((fp t + 320#64) ↦₆₄ b) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ memRegion x.lo ((fp t).toNat - x.lo.toNat) ∗ (Sav (fp t) ra t ∗ R))))
    (fun m hm => Satisfies.mono (by xent) hm) (clear hsp.symm hFW ?_)
  exact opened hk x R ra t hE hgo hbe (by rw [hregs]; exact hE.rdi) (by rw [hregs]; exact hE.rsi) ⟨hsp.symm, hsp.symm, by show s.regs.r14 = _; rw [hregs], by show s.regs.r15 = _; rw [hregs], hdf⟩ hT hW'

end

/-- **`lvl_nf` meets its contract**, at `lvl_nf_go`'s and `lvl_nf_below`'s. -/
theorem lvl_nf_meets_code {k : Nat} (hk : XInfixAt code k) (hgo : goC.Meets (Kraken.Labels.label! "lvl_nf_go")) (hbe : belowC.Meets (Kraken.Labels.label! "lvl_nf_below")) :
    (FormC.formC FormC.nfNeed nfCode).Meets 0 (Kraken.Labels.label! "lvl_nf") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨-, hdf, -⟩ := hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hargs
  have hE : TEnv x t := ⟨h1, h2, h3, h4, h5, h6, h7, h8, hacc.1, hacc.2⟩
  rw [memRegion_zero, emp_sepConj] at hmem
  exact (cuts x R ra t).runs_label (fun
    | .entry => r_entry hk x R ra t hE hgo hbe
    | .out => r_out hk x R ra t hE
    | .none => r_none hk x R ra t) .entry rfl ⟨rfl, hdf⟩ hmem

/-! ## In the text -/

end ConLecheX86.F2.Prove.Lvl.Nf.Top

namespace ConLecheX86.F2.Prove.Lvl.Nf

end ConLecheX86.F2.Prove.Lvl.Nf
