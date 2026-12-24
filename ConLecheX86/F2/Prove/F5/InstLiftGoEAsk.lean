import ConLecheX86.F2.Prove.F5.InstLiftGoECuts
import ConLecheX86.F2.Prove.F5.InstLiftGoREntry
import ConLecheX86.F2.Prove.Walk.KeyLook

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Kept.WkTab (WkSt)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The key as the text makes it. -/
theorem key_eq {V : Tables2} {x : GoArgs V} {t : MachineData} (hm : ILMemo x.vs x.st x.gen.nst x.gen) (h : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    t.regs.rdi.toBitVec + BitVec.setWidth 64 (Walk.Wn.numW x.gen.nst.num - 65535#32) <<< 32 = eKey x t := by
  unfold Walk.Wn.numW
  rw [BitVec.add_comm]
  exact Walk.Wn.keyP_reg_edge hm.1.pos hm.1.lt h rfl

theorem e_hit {V : Tables2} {x : GoArgs V} {t : MachineData} (hdi : hOf t < 2 ^ 32) {r : BitVec 32}
    (h : Walk.Wn.Key.Says (2 ^ 32) 65535 x.gen.nst.num (ILiftP x.vs x.st) (eKey x t) r) : IStable x.vs x.st (hOf t) satLbr r.toNat :=
  Walk.Wn.Key.Says.get h hdi (by decide)

theorem memo_withWk {V : Tables2} {x : GoArgs V} {v : WkSt} (h : Walk.Wn.Key.Memo (Walk.Wn.Key.Says (2 ^ 32) 65535 x.gen.nst.num (ILiftP x.vs x.st)) x.gen.nst.num { x.gen.nst with wk := v }) :
    ILMemo x.vs x.st (GoArgs.withWk x v).gen.nst (GoArgs.withWk x v).gen := ⟨h, rfl, rfl⟩

variable [XHost]

theorem call_withWk {V : Tables2} {m dd : Nat} {x : GoArgs V} {t : MachineData} (hC : Call m dd x t) {v : WkSt}
    (h : Walk.Wn.Key.Memo (Walk.Wn.Key.Says (2 ^ 32) 65535 x.gen.nst.num (ILiftP x.vs x.st)) x.gen.nst.num { x.gen.nst with wk := v }) : Call m dd (GoArgs.withWk x v) t := by
  obtain ⟨hal, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11⟩, hacc, hstk, hdd⟩ := hC
  exact ⟨hal, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, memo_withWk h, a11⟩, hacc, hstk, hdd⟩

theorem outcome_withWk {V : Tables2} {m dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {v : WkSt} (hv : v.mark = x.gen.nst.wk.mark) {st : MachineState}
    (h : OutE V m dd (GoArgs.withWk x v) R ra t st) : OutE V m dd x R ra t st := by
  have hpost : (instLiftGoEC V m dd).post (GoArgs.withWk x v) t.noMem st.data.noMem ⊢ (instLiftGoEC V m dd).post x t.noMem st.data.noMem :=
    sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (pure_intro
        ⟨h1, h2, h3, h4, h5, h6, ⟨h7.1, h7.2.1, h7.2.2.trans hv⟩, h8, h9⟩)))))
  rcases h with (⟨hpc, ⟨h1, h2, h3, h4⟩, h5, h6⟩ | h) | h
  · exact Or.inl (Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm2 => Satisfies.mono (sepConj_mono_left hpost) hm2) hm) h4⟩, h5, h6⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (own_withWk hv h)

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
