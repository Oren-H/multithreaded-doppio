import ConLecheX86.F2.Prove.F1.Gap.IdCall
import ConLecheX86.F2.Prove.F1.Gap.PgCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp Std Std.ExtHashMap
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PsView (LineAt)
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-- **A consequence rule that turns facts of the outcome's memory clause into result facts.** -/
theorem refineP [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64} (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData), c2.args y t → c2.acc y t →
      ∃ (x : α) (F : SepProp), (c2.pre y t ⊢ c1.pre x t ∗ F) ∧ c1.args x t ∧ c1.acc x t ∧
        (∀ s, c1.res x t s → (c1.post x t s ∗ F ⊢ ⌜c2.res y t s⌝ ∗ c2.post y t s)) ∧ (∀ a s, c1.ends x t a s → c2.ends y t a s)) : c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hends⟩ := hpre y t.noMem hargs hacc
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · have e2 : c1.post x t.noMem st.data.noMem ∗ (F ∗ R) ⊢ ⌜c2.res y t.noMem st.data.noMem⌝ ∗ (c2.post y t.noMem st.data.noMem ∗ R) := by
      rw [← sepConj_assoc, ← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
    have hres : c2.res y t.noMem st.data.noMem := by
      have hs := satisfies_of_sep_right (sep_mono (fun _ h => h) (fun _ h => satisfies_of_sep_right (sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e2 h) h)) hmem)
      rw [pure_sepConj] at hs
      obtain ⟨_, ⟨hφ, _⟩, _⟩ := hs
      exact hφ
    refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (Entails.trans e2 (pure_elim fun _ => entails_refl _)) h) h) hmem⟩, hk, hres⟩
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

variable [XHost]

/-- The ghost values of a call at the place `j` of a line: the state's image before it. -/
structure IdPA where
  p : PState
  img : StoreImg2
  ids : GIds
  base : BitVec 64
  L : List (BitVec 8)
  j : Nat
  κ : Nat

/-- What a call of `ps_id` is given. -/
structure IdArgs (x : IdPA) (own : Bool) (t : MachineData) : Prop where
  rdi : t.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 x.j
  line : LineAt x.L
  nolf : 0x0A#8 ∉ x.L.take x.j
  le : x.j ≤ x.L.length
  k1 : 1 ≤ x.κ
  k3 : x.κ ≤ 3
  rsi : t.regs.rsi.toBitVec = BitVec.ofNat 64 (x.κ + if own then 256 else 0)
  ok : ImgOK x.p x.img x.ids
  has : LineIn x.ids.cs x.base x.L

/-- What comes back in the registers: where the number `v` ends, and the registers kept. -/
structure IdRes (x : IdPA) (t s : MachineData) (n v : Nat) : Prop where
  num : NumAt x.L x.j n v
  rdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (x.j + n)
  rsi : s.regs.rsi = t.regs.rsi
  rdi : s.regs.rdi = t.regs.rdi
  r8 : s.regs.r8 = t.regs.r8
  r9 : s.regs.r9 = t.regs.r9
  r10 : s.regs.r10 = t.regs.r10
  r11 : s.regs.r11 = t.regs.r11

/-- **An operand read as a place.** -/
def psIdOpC : Contract IdPA where
  pre x t := (x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec x.ids
  args x t := IdArgs x false t
  post x t _ := (x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec x.ids
  res x t s := ∃ n v, IdRes x t s n v ∧ Stands (renAt x.ids.m x.κ) (renAt x.ids.r x.κ) v s.regs.rax.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ WrOK t.regs.r14.toBitVec 4096 ∧ IdAcc x.ids

/-- **The line's own number read as its place.** -/
def psIdOwnC : Contract IdPA where
  pre x t := (x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec x.ids
  args x t := IdArgs x true t
  post x t s := ∃∗ ids' : GIds,
    ⌜IdSame x.ids ids' ∧ ImgOK x.p x.img ids' ∧ (Own (farAt ids'.fs x.κ) (numOf (x.L.drop x.j)) s.regs.rax.toBitVec.toNat ∨ ids'.cap ≤ s.regs.rax.toBitVec.toNat)⌝ ∗
      ((x.base ↦ᵣ x.L) ∗ IdCells t.regs.r14.toBitVec ids')
  res x t s := ∃ n, IdRes x t s n (numOf (x.L.drop x.j))
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ WrOK t.regs.r14.toBitVec 4096 ∧ IdAcc x.ids

omit [XHost] in
/-- The law and the accesses give what the switch asks. -/
theorem offOK_of [XHost] {p : PState} {m : ConLecheX86.Model.Renum.RenMap} {img : StoreImg2} {i : ConLecheX86.Prove.F1.Apply.IdImg} {g : Bool} (h : GapOK p m img i g)
    (ha : ConLecheX86.Prove.F1.Apply.IdAcc i) : OffOK i :=
  ⟨h.room.two, h.masks.xlen, h.room.le, fun _ => h.room.lv, fun h0 => (ha.off h0).1⟩

/-- **An operand**, from `ps_id`'s contract. -/
theorem psIdOp_of {d : Nat} {e : Int64} (h : psIdC.Meets d e) : psIdOpC.Meets d e :=
  refineP (psIdAt_of h) fun y t ha hacc => by
    obtain ⟨hr, hS, -, hc, hF⟩ := hacc
    refine ⟨⟨y.base, y.L, y.j, y.κ, false, y.ids.m, y.ids.r, y.ids.toIdImg, y.ids.g, y.ids.cs, y.ids.F, y.ids.fs⟩, emp, ?_,
      ⟨ha.rdi, ha.line, ha.nolf, ha.le, ha.k1, ha.k3, ha.rsi, ha.ok.2, fun h => (by cases h), ha.has⟩, ⟨hr, hc, hS, hF, fun h => (by cases h)⟩, fun s hs => ?_, fun _ _ h => h⟩
    · simp only [psIdOpC, psIdAtC, IdCells]; xent
    · obtain ⟨⟨n, hn, hdx⟩, h1, h2, h3, h4, h5, h6⟩ := hs
      simp only [psIdAtC, sepExists_sepConj]
      refine sepExists_elim fun ids' => sepExists_elim fun g' => sepExists_elim fun F' => sepExists_elim fun fs' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨a0, _, _, _, _, a5, a6, _⟩ => ?_
      obtain ⟨rfl, rfl, rfl⟩ := a6 trivial
      obtain rfl : ids' = y.ids.toIdImg := a0.elim id fun ⟨h, _⟩ => Bool.noConfusion (show false = true from h)
      refine Entails.pure_right ⟨n, _, ⟨hn, hdx, h1, h2, h3, h4, h5, h6⟩, a5⟩ ?_
      simp only [psIdOpC, IdCells]; xent

/-- **The line's own number**, from `ps_id`'s contract. -/
theorem psIdOwn_of {d : Nat} {e : Int64} (h : psIdC.Meets d e) : psIdOwnC.Meets d e :=
  refineP (psIdAt_of h) fun y t ha hacc => by
    obtain ⟨hr, hS, hI, hc, hF⟩ := hacc
    refine ⟨⟨y.base, y.L, y.j, y.κ, true, y.ids.m, y.ids.r, y.ids.toIdImg, y.ids.g, y.ids.cs, y.ids.F, y.ids.fs⟩, emp, ?_,
      ⟨ha.rdi, ha.line, ha.nolf, ha.le, ha.k1, ha.k3, ha.rsi, ha.ok.2, fun _ => offOK_of ha.ok.1 hI, ha.has⟩, ⟨hr, hc, hS, hF, fun _ => hI.xm⟩, fun s hs => ?_, fun _ _ h => h⟩
    · simp only [psIdOwnC, psIdAtC, IdCells]; xent
    · obtain ⟨⟨n, hn, hdx⟩, h1, h2, h3, h4, h5, h6⟩ := hs
      simp only [psIdAtC, sepExists_sepConj]
      refine sepExists_elim fun ids' => sepExists_elim fun g' => sepExists_elim fun F' => sepExists_elim fun fs' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨a0, a1, a2, a3, a4, _, _, a7⟩ => ?_
      refine Entails.pure_right ⟨n, hn, hdx, h1, h2, h3, h4, h5, h6⟩ ?_
      refine Entails.sepExists_right ⟨ids', y.ids.m, y.ids.r, g', y.ids.cs, F', fs'⟩
        (Entails.pure_right ⟨⟨a0.imp_right fun ⟨_, _, g1, e⟩ => ⟨g1, e⟩, a4, rfl, rfl, rfl, a2, a3⟩, ⟨?_, a1⟩, a7 trivial⟩ ?_)
      · show GapOK _ _ _ ids' g'
        rcases a0 with e | ⟨_, _, _, e⟩
        · rw [e]; exact ha.ok.1.mark g' a4
        · rw [e]; exact ha.ok.1.off.mark g' a4
      simp only [IdCells]; xent

/-! ## A plain number -/

/-- The ghost values of a call of `ps_nat` at the place `j` of a line. -/
structure NumPA where
  base : BitVec 64
  L : List (BitVec 8)
  j : Nat

/-- **A plain number read at a place of the line**, the whole line lent. -/
def psNumC : Contract NumPA where
  pre x _ := x.base ↦ᵣ x.L
  args x t := t.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 x.j ∧ LineAt x.L ∧ 0x0A#8 ∉ x.L.take x.j ∧ x.j ≤ x.L.length
  post x _ _ := x.base ↦ᵣ x.L
  res x _ s := ∃ n v, NumAt x.L x.j n v ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (x.j + n) ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 v ∧ v < 10 ^ 19
  ends _ t a s := GiveUpAt t a s
  acc x _ := RdOK x.base x.L.length

theorem psNum_of {d : Nat} {e : Int64} (h : ConLecheX86.Prove.F1.PsNat.psNatC.Meets d e) : psNumC.Meets d e :=
  refineP h fun y t ha hacc => by
    obtain ⟨hdi, hL, hnl, hj⟩ := ha
    refine ⟨⟨y.base + BitVec.ofNat 64 y.j, y.L.drop y.j⟩, y.base ↦ᵣ y.L.take y.j, ?_, ⟨hdi, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.lineInv_drop_r3 hL hnl⟩,
      ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.rd_drop_r3 hacc hj, fun s hs => ?_, fun _ _ h => h⟩
    · show (y.base ↦ᵣ y.L) ⊢ _
      rw [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.lend_split_r3 y.base y.L hj]
      exact Entails.of_eq (sepConj_comm _ _)
    · obtain ⟨n, v, hn, hdx, hax, hv⟩ := numAt_nat hj hnl hs.1
      refine Entails.pure_right ⟨n, v, hn, by rw [hdx, ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.addr_add_r3], hax, hv⟩ ?_
      show _ ⊢ (y.base ↦ᵣ y.L)
      rw [ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.lend_split_r3 y.base y.L hj]
      exact Entails.of_eq (sepConj_comm _ _)

end ConLecheX86.F2.Prove.F1.Gap.PgL
