import ConLecheX86.F2.Prove.Head.WmHeadPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

/-- The text behind the tests: the constant's value, the piece, its head form. -/
def h5b : Program := ⸨prog|
  movl %eax, %edi
  callq const_val_at
  cmpw $0, 2(%r15,%rax,4)
  jne wm_head__close
  movl %eax, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  leaq 80(%rbp), %rcx
  subq %r13, %rcx
  shrq $2, %rcx
  subq 88(%rbp), %rcx
  callq mk_app_n
  movl %eax, %edi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  addq 80(%rbp), %rdx
  callq whnf_core
  cmpw $0, 2(%r15,%rax,4)
  jne wm_head__close
  movl %eax, %r12d
  movq 88(%rbp), %rcx
  leaq 80(%rbp), %r13
  shlq $2, %rcx
  subq %rcx, %r13
  movq %r13, %rsi⸩

section

variable [XHost] {W : KView} (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat)

/-- **What the tests leave**: the head is a definition's constant with a piece behind it. -/
structure Piece (y : KArgs (KView.withEnv W) HA) (g : HG W) (E h : Handle) (as : List Handle) (m : Nat) (nm us : Handle) (cv : CValH) (val : Handle) (hint : ConLeche.ReducibilityHint) : Prop where
  pos : as.length ≠ 0
  view : g.σ.store.viewE? h = some (.const nm us)
  small : ¬ 8 ≤ num y.fe nm
  find : y.fe.base.findH g.σ.store nm = some (.defnInfo cv val hint)
  lvls : g.σ.store.lsLen? us = some cv.lps.length
  piece : headPiece y.fe (num y.fe) g.σ.store E = some (h, as.take (as.length - m), as.drop (as.length - m))

/-- **The tests**, for every way on: a head that has no piece goes to `wm_head__close`; else the text goes on with the calls. -/
def HeadTests (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) : Prop :=
  ∀ {g : HG W} {Q E : Handle} {ts vs : List Handle} {h : Handle} {as : List Handle} {m : Nat} {s : MachineData} {X : MachineData → Prop} {Y : Int64 → MachineData → Prop},
    Core n y t b g s → Open y g Q ts vs E s → Args b g as → LiveE g.σ.store h → m ≤ as.length → headSpine g.σ.store 8 E [] 0 = some (h, as, m) →
    s.regs.rax.toBitVec.toNat = h → s.regs.rcx.toBitVec.toNat = as.length → s.regs.r8.toBitVec.toNat = m →
    (∀ (q : MachineData) (P : DataMem → Prop), Core n y t b { g with w88 := BitVec.ofNat 64 m } q → Open y { g with w88 := BitVec.ofNat 64 m } Q ts vs E q →
      headPiece y.fe (num y.fe) g.σ.store E = none → (∀ mm, P mm → mm ⊨ HMem y R ra t b { g with w88 := BitVec.ofNat 64 m }) → ExitS Y (Kraken.Labels.label! "wm_head__close") q P) →
    (∀ (q : MachineData) (nm us : Handle) (cv : CValH) (val : Handle) (hint : ConLeche.ReducibilityHint), Core n y t b { g with w88 := BitVec.ofNat 64 m } q →
      Open y { g with w88 := BitVec.ofNat 64 m } Q ts vs E q → q.regs.rax.toBitVec.toNat = h → q.regs.r13 = s.regs.r13 → Piece num y g E h as m nm us cv val hint →
      wpS h5b X Y q (Satisfies (HMem y R ra t b { g with w88 := BitVec.ofNat 64 m }))) →
    wpS h5 X Y s (Satisfies (HMem y R ra t b g))

/-- **The calls**, from the state the tests leave (`g`: the count `m` stands at 88) to `wm_head__take` or `wm_head__close`. -/
def HeadCalls (k n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) : Prop :=
  ∀ {g : HG W} {Q E : Handle} {ts vs : List Handle} {j : Nat} {h : Handle} {as : List Handle} {m : Nat} {q : MachineData} {nm us : Handle} {cv : CValH} {val : Handle}
    {hint : ConLeche.ReducibilityHint},
    Core n y t b g q → Open y g Q ts vs E q → Args b g as → j < 8 → g.w8 = BitVec.ofNat 64 j → g.w88 = BitVec.ofNat 64 m → m ≤ as.length → g.σ.store.lbr E = 0 →
    Piece num y g E h as m nm us cv val hint → q.regs.rax.toBitVec.toNat = h → q.regs.r13.toBitVec = argAt b as.length →
    core K num n y y.σ = under y.σ.store.ctx (stepsM K num n y Q ts vs (j + 1) E) g.σ →
    wpS h5b (fun s' => Runs (Host.addrOf (k + h0.length + h1.length + h2.length + h3.length + h4.length + h5.length)) s'
        ((cuts K num n y R ra t b).Tgt ((wmHeadC W K num n).Outcome 0 y R ra t) (100 + 32 * j + 20)))
      (fun a s' => Runs a s' ((cuts K num n y R ra t b).Tgt ((wmHeadC W K num n).Outcome 0 y R ra t) (100 + 32 * j + 20))) q (Satisfies (HMem y R ra t b g))

/-- **`wm_head__head`** from its two halves. -/
theorem r_head_of {k : Nat} (hk : XInfixAt code k) {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
    (hT : HeadTests num n y R ra t b) (hCl : HeadCalls K num k n y R ra t b) (g : HG W) (Q E : Handle) (ts vs : List Handle) (j : Nat) (h : Handle) (as : List Handle) (mb : Nat) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.head g Q E ts vs j h as mb) := by
  xenter hk
  obtain ⟨hC, hO, hj, hw8, hA, hlh, hE0, hml, hsp, hax, hcx, hr8, hr13, hcore⟩ := hpre
  refine hT hC hO hA hlh hml hsp hax hcx hr8 (fun q P hCq hOq hp hP => ?_) (fun q nm us cv val hint hCq hOq hq1 hq2 hpc => ?_)
  · refine exit_cut (C := cuts K num n y R ra t b) (.close { g with w88 := BitVec.ofNat 64 mb } Q E ts vs) rfl (fun mm hmm => ⟨?_, hP mm hmm, ?_⟩)
    · exact ⟨hCq.same rfl rfl hCq.df rfl rfl, hOq.words g.L48 g.w8 (BitVec.ofNat 64 mb) rfl rfl, hcore.trans (under_congr (steps_over K num hE0 hp))⟩
    · show 50 < 100 + 32 * j + 20; omega
  · exact hCl hCq hOq { hA with } hj hw8 rfl hml hE0 ⟨hpc.pos, hpc.view, hpc.small, hpc.find, hpc.lvls, hpc.piece⟩ hq1 (by rw [hq2]; exact hr13) hcore

end

end ConLecheX86.F2.Prove.Head.WmHead
