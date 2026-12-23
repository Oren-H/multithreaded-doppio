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
import ConLecheX86.F2.Prove.Walk.Wrap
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

variable [XHost]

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
    (rgoC V dm dd).post x t s = ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
      ⌜rapp x.names x.us 0 x.n t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
        PAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
      PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws' := rfl

omit [XHost] in
theorem tag8 {tag n : Nat} (h3 : tag = 5 ∨ tag = 6 ∨ tag = 7) (hn : n < 256)
    (h : BitVec.ofNat 8 tag = BitVec.ofNat 8 n) : tag = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega : tag < 2 ^ 8), Nat.mod_eq_of_lt (by omega : n < 2 ^ 8)] at this
  exact this

end ConLecheX86.F2.Prove.F11.Rapp.GoM
