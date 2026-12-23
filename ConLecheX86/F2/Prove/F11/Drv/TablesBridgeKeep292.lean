import ConLecheX86.Prove.F11.Drv.TablesBridgeKeep292
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.Tier

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Drv (TablesView FlagsView TabsQV TabsQV_of_words)

namespace ConLecheX86.F2.Prove.F11.Drv

theorem tablesKW_of_blockTablesKW_rd [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (QV : TablesView) (FA : FlagsView) (nd : Nat)
    {l : Int64}
    (hQV : ∀ pa p ts (rt rt' : BitVec 64) ws, Tbl.TQAt pa p ts rt ws → 8 * ws.length = rt'.toNat - rt.toNat →
      RdOK rt (8 * ws.length) → (Tbl.TQCells rt ws ⊢ QV pa p rt ts rt rt'))
    (h : (ConLecheX86.F2.Prove.F11.Tbl.blockTablesKW T FA nd).Meets 0 l) : (ConLecheX86.F2.Prove.F11.Drv.tablesKW T QV FA (48 + nd)).Meets 0 l := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  refine ⟨y, y.a.b.cells, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  ·
    simp only [ConLecheX86.F2.Prove.F11.Drv.tablesKW, ConLecheX86.F2.Prove.F11.Tbl.blockTablesKW, ConLecheX86.F2.Prove.F11.ibKW, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC, ConLecheX86.Prove.F11.Tbl.btSig, sepConj_emp, sepConj_assoc]
    rw [sepConj_comm y.a.b.cells]
    exact entails_refl _
  ·
    simp only [ConLecheX86.F2.Prove.F11.Drv.tablesKW, ConLecheX86.F2.Prove.F11.Tbl.blockTablesKW, ConLecheX86.F2.Prove.F11.ibKW, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC, ConLecheX86.Prove.F11.Tbl.btSig] at hargs ⊢
    obtain ⟨⟨h14, h15, ⟨hsh, hfa, hD⟩, hrep, hφ, hlo, hneed, hok⟩, -⟩ := hargs
    exact ⟨⟨h14, h15, ⟨hsh, hfa, fun ms hm => (hD ms hm).1.symm⟩, hrep, hφ, hlo, hneed, hok⟩, trivial⟩
  ·
    simp only [ConLecheX86.F2.Prove.F11.Drv.tablesKW, ConLecheX86.F2.Prove.F11.Tbl.blockTablesKW, ConLecheX86.F2.Prove.F11.ibKW, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC, ConLecheX86.Prove.F11.Tbl.btSig] at hacc ⊢
    obtain ⟨hk, hr, hxa, hst⟩ := hacc
    exact ⟨hk, hr, hxa.1, hst⟩
  ·
    intro s
    simp only [ConLecheX86.F2.Prove.F11.Drv.tablesKW, ConLecheX86.F2.Prove.F11.Tbl.blockTablesKW, ConLecheX86.F2.Prove.F11.ibKW, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC, ConLecheX86.Prove.F11.Tbl.btSig]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro hh hp
    rw [sepConj_assoc, pure_sepConj] at hp
    rw [pure_sepConj]
    obtain ⟨hP, hc⟩ := hp
    refine ⟨hP, ?_⟩
    have hle : y.rt.toNat ≤ rt'.toNat := hP.1.2.2.2.2.2.2.2.2.1
    have hle2 : rt'.toNat ≤ y.rl.toNat := hP.1.2.2.2.2.2.2.2.2.2.le2
    have hwr : WrOK y.rt (y.rl.toNat - y.rt.toNat) := hacc.2.1.2.2.2
    have hO : Tbl.btOut y.a v s y.rt rt' ⊢
        (match (generalizing := false) v with
          | none => memRegion y.rt (rt'.toNat - y.rt.toNat)
          | some Q => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
              ⌜y.rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
              (memRegion y.rt (r1.toNat - y.rt.toNat) ∗ QV y.a.pa y.a.p s.regs.rax.toBitVec Q r1 r2 ∗
                memRegion r2 (rt'.toNat - r2.toNat))) := by
      cases v with
      | none => exact entails_refl _
      | some ts =>
        refine sepExists_elim fun ws => ?_
        refine Entails.sepExists_right y.rt (Entails.sepExists_right rt' ?_)
        intro h2 hq
        rw [pure_sepConj] at hq ⊢
        obtain ⟨⟨hTQ, hlen, hrax⟩, hw⟩ := hq
        refine ⟨⟨Nat.le_refl _, hle, Nat.le_refl _⟩, ?_⟩
        simp only [Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_emp]
        rw [hrax]
        have hrd : RdOK y.rt (8 * ws.length) :=
          RdOK.within_wr hwr (by
            have := y.rt.isLt
            rw [BitVec.toNat_sub]
            omega)
        exact hQV _ _ _ _ _ _ hTQ hlen hrd h2 hw
    have rot : ∀ A B C : SepProp, (A ∗ B ∗ C) ⊢ (C ∗ A ∗ B) := fun A B C => by
      rw [sepConj_comm B C, sepConj_left_comm]; exact entails_refl _
    refine (?_ : _ ⊢ _) hh hc
    simp only [sepConj_assoc]
    refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))
    exact entails_trans (rot _ _ _) (sepConj_mono_right (sepConj_mono_left hO))

theorem tablesKW_TabsQV_of_blockTablesKW [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) (FA : FlagsView) (nd : Nat) {l : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Tbl.blockTablesKW T FA nd).Meets 0 l) : (ConLecheX86.F2.Prove.F11.Drv.tablesKW T TabsQV FA (48 + nd)).Meets 0 l :=
  tablesKW_of_blockTablesKW_rd T TabsQV FA nd
    (fun pa p ts rt rt' ws hq hlen hrd => TabsQV_of_words pa p ts rt rt' ws hq hlen hrd) h

end ConLecheX86.F2.Prove.F11.Drv

/-! Axiom print. -/
