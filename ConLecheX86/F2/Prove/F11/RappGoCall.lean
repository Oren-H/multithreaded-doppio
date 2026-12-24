import ConLecheX86.F2.Prove.F11.RappGoRMemo
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappGoCuts
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callW)

theorem wpS_callGo {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} (hc : MeetsW c X d e) {x : α} {F : SepProp} (hd : 8 + d < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.pre x (callEntry s 0).noMem ∗ F)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), X x F ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have e0 : 8 + d - 8 - d = 0 := by lia
  have hcarve := room_carve (s.regs.get64 .rsp) (Nat.le_refl (8 + d)) hd
  rw [e0, memRegion_zero, sepConj_emp] at hcarve
  refine wpS_callW htgt hc (x := x) (F := F) (D := 8 + d) (Nat.le_refl _) hd ?_ hal hdf hargs (fun s' h => ?_) hend (fun m ra st h => ?_) hacc hstk
  · rw [hcarve, sepConj_assoc]; exact hmem
  · have h' := hret s' h
    rw [hcarve, sepConj_assoc]; exact h'
  · rw [e0, memRegion_zero, emp_sepConj] at h
    exact hway m ra st h

/-- Open an existential of a callee's post (the third factor, after the return cell and the reservation). -/
theorem oE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨h0, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact h a m ⟨h0, hh, hk⟩

/-- Take the pure fact of a callee's post. -/
theorem oP {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨h0, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h hh.1 m ⟨h0, hh.2, hk⟩

theorem rgoC_post (V : Tables2) (dm dd : Nat) (x : PA V) (t s : MachineData) :
    (rgoC V dm dd).post x t s = ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : NumSt,
      ⌜rapp x.names x.us 0 x.n t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
        PAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
      PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws' := rfl

omit [XHost] in
theorem tag8 {tag n : Nat} (h3 : tag = 5 ∨ tag = 6 ∨ tag = 7) (hn : n < 256)
    (h : BitVec.ofNat 8 tag = BitVec.ofNat 8 n) : tag = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by lia : tag < 2 ^ 8), Nat.mod_eq_of_lt (by lia : n < 2 ^ 8)] at this
  exact this

end ConLecheX86.F2.Prove.F11.Rapp.GoM
