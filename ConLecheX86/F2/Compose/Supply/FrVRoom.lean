import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Compose.Bridge.B11Room
import ConLecheX86.F2.Compose.Bridge.GenPartGeo
import ConLecheX86.F2.Prove.F1.PgViewCB
import ConLecheX86.F2.Prove.F1.PsLines2NmView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.FrMain (FrKeep frV)
open ConLecheX86.F2.Prove.Store (mkVRC2)
open ConLecheX86.F2.Compose.Supply.FrVMakers (frKeep_one frKeep_oneC)

namespace ConLecheX86.F2.Compose.Supply.FrVRoom

variable [XHost] {T : BiTabs} {d : Nat} {e : Int64}

/-- **A maker over `T.V` that keeps T_APP's room is one over `frV T`** when its model step keeps the front's facts. -/
theorem mkVRC_frV {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat}
    {E : MachineData → SepProp} {eacc : MachineData → Prop} (hm : (mkVRC2 T.V need model fw E eacc).Meets d e) (hk : FrKeep need model fw) :
    (mkVRC2 (frV T) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hv, hfl, he2, hc3, hdz, hfp⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hv, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · simp only [mkVRC2, mkVC2, sepConj_emp]; exact entails_refl _
  · intro s
    simp only [mkVRC2, sepConj_emp]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    refine pure_elim fun ⟨hmod, hso', hv', hva', hg, hfr, hpz, hak⟩ => ?_
    have hk' := hk y.st st' y.img img' t.noMem _ hmod hneed hso hso' hg hfr ⟨hfl, he2, hc3, hdz⟩
    intro hp hh
    exact sepExists_intro st' hp (sepExists_intro img' hp (sepExists_intro vi' hp
      (pure_intro ⟨hmod, hso', ⟨hv', hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2, hpz hfp⟩, hva', hg, hfr, hpz, hak⟩ hp hh)))

theorem mkNStrVRC_frV (hm : (ConLecheX86.F2.Prove.Store.mkNStrVRC T.V).Meets d e) : (ConLecheX86.F2.Prove.Store.mkNStrVRC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkNStrVRC at hm ⊢
  exact mkVRC_frV hm (frKeep_one (fun t => .n (.str t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkNNumVRC_frV (hm : (ConLecheX86.F2.Prove.Store.mkNNumVRC T.V).Meets d e) : (ConLecheX86.F2.Prove.Store.mkNNumVRC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkNNumVRC at hm ⊢
  exact mkVRC_frV hm (frKeep_one (fun t => .n (.num t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ ⟨_, _, h⟩ => nomatch h) (fun _ _ => by decide))

theorem mkConstVRC_frV (hm : (ConLecheX86.F2.Prove.Store.mkConstVRC T.V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkConstVRC (frV T)).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.mkConstVRC at hm ⊢
  exact mkVRC_frV hm (frKeep_one (fun t => .e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun _ _ => rfl) (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide))

theorem internStrVRC_frV {x : String} (hm : (ConLecheX86.F2.Prove.Store.internStrVRC T.V x).Meets d e) :
    (ConLecheX86.F2.Prove.Store.internStrVRC (frV T) x).Meets d e := by
  unfold ConLecheX86.F2.Prove.Store.internStrVRC at hm ⊢
  exact mkVRC_frV hm (frKeep_oneC (fun _ => .s x) (fun _ _ => rfl)
    (fun _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h) (fun _ ⟨_, _, h⟩ => nomatch h)
    (fun _ ⟨_, h⟩ => nomatch h))

/-- **A name line keeps the reader's view** with the three bases kept. -/
theorem nameKeep_lineFcB (cap : Nat) (pre : Array DeclH) :
    ConLecheX86.F2.Prove.F1.PsLines2.NameKeep ((ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.lineFcB cap).view pre) :=
  fun hk he => ConLecheX86.F2.Prove.F1.PsLines2.nameKeep_lineFc cap pre hk he

end ConLecheX86.F2.Compose.Supply.FrVRoom
