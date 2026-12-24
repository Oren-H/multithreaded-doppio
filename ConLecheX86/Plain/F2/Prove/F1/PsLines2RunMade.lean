import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppH
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Made

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- The last byte of an id's image is a digit. -/
theorem Due.top {n N : Nat} {r : BitVec 64} (h : Due n N r) (h3 : 3 ≤ n) : 48 ≤ byteAt r 7 ∧ byteAt r 7 ≤ 57 := by
  cases h with
  | img pre hpre h1 h2 h =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨q, a, b, c, hN, ha, hb, hc⟩ := dig3_ex N
    have hu := imgW_upper hpre hN ha hb hc
    rw [h, hu.2.2.1]; omega
  | dead h3 h4 h5 h6 h7 => exact h7

omit [XHost] in
theorem ult_nat {r : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) : r.ult (BitVec.ofNat 64 c) = true ↔ r.toNat < c := by
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [XHost] in
/-- One more in the last byte, without a carry. -/
theorem add_one7 {r : BitVec 64} (h : r.toNat < 2 ^ 64 - 2 ^ 56) :
    (r + 72057594037927936#64).toNat = r.toNat + 72057594037927936 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72057594037927936 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem ult_of_add {r : BitVec 64} (h7 : byteAt r 7 ≤ 57) (h : (r + 72057594037927936#64).ult 4179340454199820288#64 = true) :
    r.ult 4107282860161892352#64 = true := by
  have hr := r.isLt
  have h8 : r.toNat < 58 * 2 ^ 56 := by
    unfold byteAt at h7
    rw [show 2 ^ (8 * 7) = 72057594037927936 from rfl] at h7
    generalize r.toNat = N at *
    omega
  rw [ult_nat (by decide), add_one7 (by omega)] at h
  rw [ult_nat (by decide)]; omega

omit [XHost] in
theorem ult_not_add {r : BitVec 64} (h : (r + 72057594037927936#64).ult 4179340454199820288#64 = false) :
    r.ult 4107282860161892352#64 = false := by
  cases hc : r.ult 4107282860161892352#64 with
  | false => rfl
  | true =>
    exfalso
    rw [ult_nat (by decide)] at hc
    have h' : (r + 72057594037927936#64).ult 4179340454199820288#64 = true := by
      rw [ult_nat (by decide), add_one7 (by omega)]; omega
    rw [h'] at h; exact Bool.noConfusion h

omit [XHost] in
/-- **One id on when the last digit is no nine**, whatever is known. -/
theorem MidSt.one {N : Nat} {r : BitVec 64} {o : BitVec 32} {ie fn : BitVec 64} (h : MidSt N r o ie fn)
    (hu : (r + 72057594037927936#64).ult 4179340454199820288#64 = true) : PredSt (N + 1) r (r + 72057594037927936#64) o ie fn := by
  cases h with
  | none h13 ho hi hf =>
    refine .none h13 ?_ ho hi hf
    have e : (r + 72057594037927936#64).toNat % 256 = r.toNat % 256 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72057594037927936 < 2 ^ 64), Nat.mod_mod_of_dvd _ (by decide),
        show 72057594037927936 = 256 * 281474976710656 from rfl, Nat.add_mul_mod_self_left]
    rw [e]; exact h13
  | live n d1 d2 h3 h9 ho hi hf hd h1 =>
    exact MidSt.step (.live n d1 d2 h3 h9 ho hi hf hd h1) (nextImg_one (ult_of_add ((Due.top hd) h3).2 hu))

omit [XHost] in
/-- **One id on when the last digit is no nine**, for a live image. -/
theorem LiveN.one {n N : Nat} {r : BitVec 64} {g : Rd} (h : LiveN n N r g) (h3 : 3 ≤ n) (hu : (r + 72057594037927936#64).ult 4179340454199820288#64 = true) :
    LiveN n (N + 1) (r + 72057594037927936#64) g := by
  obtain ⟨d1, d2, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hr := nextImg_one (ult_of_add ((Due.top a6) h3).2 hu)
  exact ⟨d1, d2, a1, a2, a3, a4, fun h => by have := a5 h; omega, a6.next h3 hr, fun hn => by subst hn; rw [a7 rfl]; exact (first9_congr (a6.first_nine hr)).symm⟩

inductive RMCut where
  | entry

/-- The cut table of the step, from one state `s0`. -/
def rmcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q' : PImg V (withTab W)) (g : Rd)
    (s0 : MachineData) : Cuts RMCut where
  lab
    | .entry => "ps_plain__run_made"
  pre
    | .entry => fun s => s = s0
  mem
    | .entry => fun s => Satisfies (LoopMem dc x R ra t q' g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem rm_entry {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
    {T : MachineState → Prop} (hon : ∀ p' q', ReH LG room dc x R ra t (j + 1) p' q' T) (hcarry : ∀ p' q', CarryH LG room dc x R ra t (j + 1) p' q' T)
    (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s0 : MachineData)
    (hC : LoopCore (fun _ => LG p') room dc x t j p q g s0) (hM : MadeOK room x t.regs.r14.toBitVec j p q e h p' q')
    (hnc : p.exprs.size < q.ids.cap) (hj1 : j + 1 < x.ls.length) (hw6 : Win (bytesU x.L) (off x.ls (j + 1)) kApp6)
    (hbx : s0.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1))) (hrax : s0.regs.rax.toBitVec.toNat = h)
    (h10 : s0.regs.r10.toBitVec = g.off.signExtend 64) (hmid : MidSt p.exprs.size s0.regs.r13.toBitVec g.off g.ie g.fn)
    (hlive : ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s0.regs.r13.toBitVec g)
    (hcn0 : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) q.ids.cap g.cnt) :
    (rmcuts dc x R ra t q' g s0).Region (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  have hs0 : s = s0 := hpre
  subst hs0
  have hC' : LoopCore (fun _ t v n => p.exprs.size < q.ids.cap → LG p' t v n) room dc x t j p q g s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hC
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun _ _ _ hg _ => hg, h20.lim, h20.bare⟩⟩
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hcap := hok.1.cap
  have hids := hM.ids
  have hnc' : q.ids.ne < q.ids.cap := by omega
  have hcn : CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q'.ids.ne + 1) q'.ids.cap g.cnt := by
    rw [hids]; exact hcn0
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := hacc.2.2.1.2.2.1
  have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = h := by
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hM.img hM.dec).2.2
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt h32]
  have hix : (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64 - q.ids.ex.base).toNat = 4 * q.ids.ne := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have k1 : WrOK (q.ids.ex.base + BitVec.ofNat 64 q.ids.ne * 4#64) 4 := hEx.within (by rw [hix]; omega)
  have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by rw [BitVec.ofNat_add]
  have hsz' : p'.exprs.size = p.exprs.size + 1 := by rw [hM.exprs, Array.size_push]
  have h11 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) =
      (exAt (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)).ids (p'.exprs.size - 1)).setWidth 64 := by
    show _ = BitVec.setWidth 64 ((q'.ids.ex.cells.set q'.ids.ne _).getD _ 0#32)
    rw [hids, hsz', Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hcore := fun (s' : MachineData) hrsp h14 h15 hdf hk hbp => MadeOK.core (s' := s') hC' hM hnc' hv g.fn g.ie g.off g.cnt hrsp h14 h15 hdf hk hbp
  have hback : ∀ m : DataMem, Satisfies (LoopMem dc x R ra t (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x R ra t (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt }
        s.regs.rsp.toBitVec) m := fun _ h => h
  simp only [LoopMem, PCells, IdCells, toW]
  rw [← h14, ← h15, hids]
  xrun hk stops ["ps_plain__app_re", "ps_plain__carry"]
  · rename_i hu
    refine exit_end fun m hm => hon p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt } _
      ⟨⟨hcore _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, hbx, fun _ => ⟨by omega, h11⟩, ?_⟩, hj1, hw6, by decide, h10, hcn⟩ ?_ (hback _ ?_)
    · rw [hsz']; exact MidSt.one hmid hu
    · rw [hsz']; exact hlive.elim fun n h => ⟨n, h.1, h.2.1, h.2.2.one h.1 hu⟩
    · simp only [LoopMem, PCells, IdCells, toW, RdCells]
      rw [← h14, ← h15, hids]
      rw [i4, i1] at hm
      simp only [RdCells] at hm
      xsep hm
  · rename_i hu
    refine exit_end fun m hm => hcarry p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) { g with fn := g.fn, ie := g.ie, off := g.off, cnt := g.cnt } _
      ⟨hcore _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hbp, hbx, ⟨by omega, h11⟩, ?_⟩ hcn rfl (ult_not_add hu) (hback _ ?_)
    · rw [hsz', Nat.add_sub_cancel]; exact hmid
    · simp only [LoopMem, PCells, IdCells, toW, RdCells]
      rw [← h14, ← h15, hids]
      rw [i4, i1] at hm
      simp only [RdCells] at hm
      xsep hm

/-- **A line whose node was made in place, to the next line.** -/
theorem runMade_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
    {T : MachineState → Prop} (hon : ∀ p' q', ReH LG room dc x R ra t (j + 1) p' q' T)
    (hcarry : ∀ p' q', CarryH LG room dc x R ra t (j + 1) p' q' T) : RunMadeH LG room dc x R ra t j p q T := by
  intro g e h p' q' s hC hM hnc hj1 hw6 hbx hrax h10 hmid hlive hcn hm
  have hR : ∀ c, (rmcuts dc x R ra t q' g s).Region (fun st => Runs st.pc st.data T) c
    | .entry => rm_entry hk LG room dc x R ra t j p q hon hcarry g e h p' q' s hC hM hnc hj1 hw6 hbx hrax h10 hmid hlive hcn
  exact runs_trans ((rmcuts dc x R ra t q' g s).runs_label hR .entry rfl rfl hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
