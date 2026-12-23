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
  have i0 : (s1.regs.rax.toBitVec - x.x.e.rb).toNat / 8 = o := by omega
  have i2 : (s1.regs.rax.toBitVec + 16#64 - x.x.e.rb).toNat / 8 = o + 2 := by omega
  have i1 : (s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat / 8 = o + 1 := by omega
  have m1 : (s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat % 8 = 4 := by omega
  obtain ⟨fk, ft, fc, fl⟩ := crec_fields hc
  have hK0 := iff_zero hsi hkd
  have hLP := iff_zero hcx (by omega : x.a.lp < 2 ^ 32)
  have hKD := iff_kind (w := x.x.e.rws.getD ((s1.regs.rax.toBitVec - x.x.e.rb).toNat / 8) 0#64) (n := ckOf c)
    hsi hkd (by rw [i0]; exact fk)
  have hTY := iff_type (w := x.x.e.rws.getD ((s1.regs.rax.toBitVec + 16#64 - x.x.e.rb).toNat / 8) 0#64)
    (n := c.cv.type) hdx ht32 (by rw [i2]; exact ft)
  have hCT := iff_count fc
  have hk4 := off_count (w := x.x.e.rws.getD (o + 1) 0#64) hdx1
  have hlw : 1 ≤ listWords c.cv.lps.length := by unfold listWords; omega
  have hwE := heacc.2.2.2
  have ra0 : RdOK s1.regs.rax.toBitVec 1 := by
    rw [X86WP.eq_add_of_toNat e0]; exact X86WP.RdOK.of_wr (hwE.sub _ 1 (by omega))
  have ra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
    rw [X86WP.eq_add_of_toNat e2]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
  have ra12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := by
    rw [X86WP.eq_add_of_toNat e1]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
  refine wpS_rd (ea := s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (x.x.e.rws.getD ((s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat / 8) 0#64 >>>
        (8 * ((s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat % 8)))) <<< 3) (w := .W32)
    (v := (x.x.e.rws.getD (fld (x.x.e.rws.getD (o + 1) 0#64) 32 32) 0#64).setWidth 32) ?_ (fun hrd4 => ?_)
  · rw [i1, m1]
    have e8 := Nat.mul_div_cancel_left (fld (x.x.e.rws.getD (o + 1) 0#64) 32 32) (by decide : 0 < 8)
    rw [← e8]
    exact ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (a := x.x.e.rb) (ws := x.x.e.rws)
      (by xent) hk4 (by omega) (by rw [e8]; omega)
  have hacc4 : RdOK (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (x.x.e.rws.getD ((s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat / 8) 0#64 >>>
        (8 * ((s1.regs.rax.toBitVec + 12#64 - x.x.e.rb).toNat % 8)))) <<< 3) 4 := by
    rw [i1, m1, X86WP.eq_add_of_toNat hk4]
    exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
  xnorm_at hrd4
  xrun hk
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
