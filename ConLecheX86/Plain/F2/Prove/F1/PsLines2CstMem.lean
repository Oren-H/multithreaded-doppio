import ConLecheX86.Plain.F2.Prove.F1.PsLines2CstHit
import ConLecheX86.Plain.F2.Prove.F1.PsLines2CstList
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.F1.PaBVar

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]
open ConLecheX86.Prove.F1.Apply (any_absorb any_frame)

omit [XHost] in
/-- The two names of a list of words of 32 bits. -/
theorem words32_same (vs : List (BitVec 32)) : ∀ a : BitVec 64, X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs with
  | nil => intro a; rfl
  | cons v vs ih => intro a; rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- The reader's own memory without the buffer of levels and the saved words. -/
def RdC (S : BitVec 64) (g : Rd) : SepProp :=
  ((S + 2097152#64) ↦₆₄* g.kn) ∗ (X86WP.Heap.pointsToWords32 (S + 2129920#64) g.vn) ∗
    ((S + 2162688#64) ↦₆₄* g.km) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) g.vm) ∗
    ((S + 2359296#64) ↦₆₄* g.kl) ∗ (X86WP.Heap.pointsToWords32 (S + 2392064#64) g.vl) ∗
    ((S + 2424832#64) ↦₆₄ g.nimg) ∗ ((S + 2424840#64) ↦₆₄ g.pimg) ∗ ((S + 2424848#64) ↦₃₂ g.noff) ∗
    ((S + 2424852#64) ↦₃₂ g.last) ∗ ((S + 2424856#64) ↦₃₂ g.pnam) ∗ ((S + 2424888#64) ↦₆₄ g.lim)

omit [XHost] in
theorem rdB_saved (S : BitVec 64) (g : Rd) : RdB S g = (memRegion (S + 2424860#64) 4 ∗ memRegion (S + 2424864#64) 8 ∗
    memRegion (S + 2424872#64) 8 ∗ memRegion (S + 2424880#64) 8 ∗ RdC S g) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by omega)
  have e : memRegion (S + 2424860#64) 28 = (memRegion (S + 2424860#64) 4 ∗ memRegion (S + 2424864#64) 8 ∗
      memRegion (S + 2424872#64) 8 ∗ memRegion (S + 2424880#64) 8) := by
    rw [h _ 4 24 28 rfl (by decide), h _ 8 16 24 rfl (by decide), h _ 8 8 16 rfl (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  unfold RdB RdC
  rw [e]
  generalize memRegion (S + 2424860#64) 4 = A1; generalize memRegion (S + 2424864#64) 8 = A2
  generalize memRegion (S + 2424872#64) 8 = A3; generalize memRegion (S + 2424880#64) 8 = A4
  ac_rfl

/-- The loop's memory from the open one: the handles `hs` and the rest of the buffer, the three saved words in any state. -/
theorem lend_out {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {hs rest : List (BitVec 32)} {X1 X2 X3 : SepProp} (hl : hs.length + rest.length = 32)
    (h1 : X1 ⊢ memRegion (t.regs.r14.toBitVec + 2424864#64) 8) (h2 : X2 ⊢ memRegion (t.regs.r14.toBitVec + 2424872#64) 8)
    (h3 : X3 ⊢ memRegion (t.regs.r14.toBitVec + 2424880#64) 8) :
    ConLecheX86.Prove.Store.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64) hs ∗
      X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64 + BitVec.ofNat 64 (4 * hs.length)) rest ∗
      memRegion (t.regs.r14.toBitVec + 2424860#64) 4 ∗ X1 ∗ X2 ∗ X3 ∗ RdC t.regs.r14.toBitVec g ∗ LoopF dc x R ra t q g r ⊢
      LoopMem dc x R ra t q g r := by
  rw [loopMem_buf, rdB_saved, ← words32_same]
  have e : memRegion (t.regs.r14.toBitVec + 2424896#64) 128 = (memRegion (t.regs.r14.toBitVec + 2424896#64) (4 * hs.length) ∗
      memRegion (t.regs.r14.toBitVec + 2424896#64 + BitVec.ofNat 64 (4 * hs.length)) (4 * rest.length)) := by
    rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega
  rw [e]
  simp only [SepProp.sepConj_assoc]
  exact sepConj_mono (words32_reg _ _ (by omega)) (sepConj_mono (words32_reg _ _ (by omega)) (sepConj_mono (entails_refl _)
    (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (entails_refl _))))))

omit [XHost] in
theorem lvs_index {p : PState} {img : StoreImg2} {ids : IdImg} (hok : ConLecheX86.F2.Prove.F1.Apply.ImgOK p img ids) {us : List Nat}
    (hus : ∀ u ∈ us, u < p.levels.size) {l : Handle} {st1 : Store} (hm : p.st.internLsC2 (lvHs p us) = some (l, st1)) :
    st1.index[Node.ls (lvHs p us)]? = some l := by
  have hk : p.st.KidsOK (.ls (lvHs p us)) := by
    intro h hh
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
    simp only [Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
    exact hok.lvDec _ (Array.getElem_mem _)
  obtain ⟨hwf', -, hN, -⟩ := ConLecheX86.Link.internC2_spec (v := .ls (lvHs p us)) hok.st.wf hk hm
  exact (hwf'.index _ _).mpr hN

/-- The list's text from the line's. -/
theorem listAt_of_pre {x : LsArgs V (withTab W)} {j J : Nat} {sN sU : List UInt8} {us : List Nat}
    (wK : Pre x j J (cPre sN ++ (sU ++ [0x5D]))) (hU : UsText sU us) :
    ListAt (x.L.drop (off x.ls j + (cPre sN).length)) (sU ++ [0x5D]).length us := by
  refine ⟨sU, hU, ?_⟩
  have w := win_sub wK.win (cPre sN).length (sU ++ [0x5D]) (by rw [List.drop_left, List.take_length])
    (Nat.le_of_eq List.length_append.symm)
  unfold Win at w
  rw [ConLecheX86.Prove.F1.PsLines.bytesU_take, ConLecheX86.Prove.F1.PsLines.bytesU_drop]
  exact w

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
