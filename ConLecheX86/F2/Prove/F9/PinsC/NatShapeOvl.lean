import ConLecheX86.F2.Prove.F9.PinsC.NatShapeBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem found_ovl {k : Nat} (hk : XInfixAt code k) {T : Tables2} {x : QArgs T NSArgs} {R : SepProp} {ra : Int64}
    {t s s1 : MachineData} {f' : Nat} {v : NodeN} {c : CInfoH} {o : Nat}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : Kraken.X64.Stack.EntryAligned s)
    (h14 : s.regs.r14.toBitVec = x.x.S) (h15 : s.regs.r15.toBitVec = x.x.B)
    (hdi : s.regs.rdi.toBitVec.toNat = x.a.n) (hnv : x.x.st.node? x.a.n = some (Node.n v))
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.kd) (hkd : x.a.kd < 2 ^ 32)
    (hdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.t) (ht32 : x.a.t < 2 ^ 32)
    (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.lp) (hlp : x.a.lp ≤ 1)
    (hrep : QRep x.x) (hsacc : StoreAcc2 x.x.B x.x.S x.x.img) (htacc : T.acc x.x.S x.x.tv)
    (heacc : EnvAcc x.x.e) (hhacc : RdOK (x.x.S + 8192#64) (4 * x.x.hs.length))
    (hwacc : WrOK x.x.wb (8 * Walk.aWords))
    (hroom32 : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat) (harea' : StackArea x.x.lo s.regs.rsp.toBitVec)
    (hsr : RdOK (s.regs.rsp.toBitVec - 32#64) (32 + 8)) (hsw : WrOK (s.regs.rsp.toBitVec - 32#64) (32 + 8))
    (h14' : s.regs.r14 = t.regs.r14) (h15' : s.regs.r15 = t.regs.r15)
    (hf' : f' ≤ x.x.f) (hfv : EnvV.findV x.x.st x.x.V x.a.n = some c)
    (hax : s1.regs.rax.toBitVec = x.x.e.rb + BitVec.ofNat 64 (8 * o)) (hdx1 : s1.regs.rdx.toBitVec = x.x.e.rb)
    (hc : CRecOK x.x.e.rws x.x.e.rt o c) :
    FoundGoal k T x R ra t s s1 f' := by
  unfold FoundGoal
  have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.env ⟨o, Or.inr ⟨hax, hdx1, hc⟩⟩
  have hg := hrep.env.rb_geom
  have hlen := hrep.env.rt_le
  have ho6 := hc.1
  obtain ⟨e0, e2, e1⟩ := off3 hax (Nat.le_of_lt hg.2) (Nat.le_trans ho6 hlen)
  obtain ⟨fk, ft, fc, fl⟩ := crec_fields hc
  have hk4 := off_count (w := x.x.e.rws.getD (o + 1) 0#64) hdx1
  have hlw : 1 ≤ listWords c.cv.lps.length := by unfold listWords; omega
  have hwE := heacc.2.2.2
  have e2' : (s1.regs.rax.toBitVec + 16#64 - x.x.e.rb).toNat = 8 * (o + 2) := by omega
  have e1' : (s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat = 8 * (o + 1) + 4 := by omega
  have ra0 : RdOK s1.regs.rax.toBitVec 1 := by
    rw [X86WP.eq_add_of_toNat e0]; exact X86WP.RdOK.of_wr (hwE.sub _ 1 (by omega))
  have ra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
    rw [X86WP.eq_add_of_toNat e2]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
  have ra12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := by
    rw [X86WP.eq_add_of_toNat e1]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
  have ra4 : RdOK (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (x.x.e.rws.getD (o + 1) 0#64 >>> (8 * 4))) <<< 3) 4 := by
    rw [X86WP.eq_add_of_toNat hk4]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
  refine wpS_rd (rd_lo (i := o) (w := .W8) (by xent) e0 (by omega)) (fun rd0 => ?_)
  refine wpS_rd (rd_lo (i := o + 2) (w := .W32) (by xent) e2' (by omega)) (fun rd16 => ?_)
  refine wpS_rd (rd_hi (i := o + 1) (by xent) e1' (by omega)) (fun rd12 => ?_)
  refine wpS_rd (rd_lo (w := .W32) (by xent) hk4 (by omega)) (fun rd4 => ?_)
  have hK0 := iff_zero hsi hkd
  have hLP := iff_zero hcx (by omega : x.a.lp < 2 ^ 32)
  have hKD := iff_kind hsi hkd fk
  have hTY := iff_type hdx ht32 ft
  have hCT := iff_count fc
  xnorm_at rd0
  xnorm_at rd16
  xnorm_at rd12
  xnorm_at rd4
  have E := fun (_ : Unit) => (⟨hK0, hLP, hKD, hTY, hCT⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hK0 hLP hKD hTY hCT fk ft fc fl hk4 e0 e1 e2 e1' e2' hwE hlw hc hg hlen ho6 hax hdx1
  generalize x.x.e.rws.getD (o + 1) 0#64 >>> (8 * 4) = v12 at *
  xrun hk
  all_goals obtain ⟨hK0, hLP, hKD, hTY, hCT⟩ := E ()
  all_goals (try exact absurd ‹s1.regs.rax.toBitVec = 0#64› hne0)
  all_goals xcut .out
  all_goals first
    | exact out_obl hsp hsaved hf' hm
    | decide
    | (refine out_pre_of (b := false) hsp (by exact rfl) (by exact rfl) (by exact hsaved.2.1) (by exact h14')
              (by exact h15') (by exact hkept) ?_ (by exact rfl) h14 h15 h14' h15' hroom32 hrep hsr
       rw [nsm_some hfv]
       simp only [beq_eq_false_iff_ne, ne_eq, hK0, hLP, hKD, hTY, hCT] at *
       first
         | exact nb_ty ‹_›
         | exact nb_kd ‹_› ‹_›
         | exact nb_lp ‹_› ‹_›)
    | (refine out_pre_of (b := true) hsp (by exact rfl) (by exact rfl) (by exact hsaved.2.1) (by exact h14')
              (by exact h15') (by exact hkept) ?_ (by exact rfl) h14 h15 h14' h15' hroom32 hrep hsr
       rw [nsm_some hfv]
       simp only [beq_eq_false_iff_ne, ne_eq, hK0, hLP, hKD, hTY, hCT] at *
       first
         | exact nb_true (.inl ‹_›) ‹_› (.inl ‹_›)
         | exact nb_true (.inl ‹_›) ‹_› (.inr ‹_›)
         | exact nb_true (.inr ‹_›) ‹_› (.inl ‹_›)
         | exact nb_true (.inr ‹_›) ‹_› (.inr ‹_›))

end ConLecheX86.F2.Prove.F9.PinsC.NatShape
