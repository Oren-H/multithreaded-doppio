import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86.Hand.Prove.Lvl.LlqLaw
import ConLecheX86.F2.Prove.Lvl.LvlIntern
import ConLecheX86.F2.Prove.Lvl.LeqCode
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Flush.Below.Levels2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.Hand.Prove.Lvl.LeqLlq ConLecheX86.Hand.Prove.Lvl.LlqT ConLecheX86.Hand.Prove.Lvl.LlqLaw
open ConLecheX86.Hand.LlqReplay

namespace ConLecheX86.Hand.Prove.Lvl.LlqLift

variable [XHost]

/-- The ghost values at `V` of a level call at `llqT V`. -/
def down {V : Tables2} (x : LArgs (llqT V)) : LArgs V := ⟨x.σ, x.img, x.vi.1, x.lo, x.lim⟩

/-- The cells at `llqT V` are the cells at `V` and the table's words. -/
theorem cells_llq {V : Tables2} (B S : BitVec 64) (img : StoreImg2) (p : (llqT V).Img) (lim : BitVec 64)
    (M : SepProp) :
    (LCells (llqT V) B S img p lim ∗ M) = (LCells V B S img p.1 lim ∗ M) ∗ (llqBase S ↦₆₄* p.2) := by
  simp only [LCells, llqT]
  ac_rfl

/-- What a level call leaves at `V` gives what it leaves at `llqT V` with the table's words unchanged. -/
theorem lpost_llq {V : Tables2} {S : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi' : V.Img}
    {q : List (BitVec 64)} (hP : LPost V S σ σ' img img' vi') (himg : StoreImgOK2 σ.store img)
    (hls : LsRel σ img.us) (hlen : q.length = 2 ^ 21) (hI : LlqI σ.store img q)
    (hW : WrOK (llqBase S) 16777216) (hab : LvAbove σ σ') :
    LPost (llqT V) S σ σ' img img' (vi', q) where
  imgOK := hP.imgOK
  tabs := ⟨hP.tabs, hlen, LlqI.up hI rfl himg.wf2.toWF hls rfl hP.imgOK.wf2.toWF hP.ls hab, σ', rfl, hP.ls⟩
  tacc := ⟨hP.tacc, hW⟩
  ls := hP.ls
  grow := hP.grow
  ext := hP.ext
  only := hP.only
  fresh := hP.fresh
  decl := hP.decl
  natRes := hP.natRes
  strRes := hP.strRes
  rbits := hP.rbits

/-- **A level function's contract at `V` is its contract at `llqT V`**, when every run of its model from a start
state with the start condition ends above it. -/
theorem lvC_llq {V : Tables2} {need : Nat} {ok : LArgs V → MachineData → Prop} {α : Type}
    {run : MachineData → RM α} {res : MachineData → RState → RState → α → MachineData → Prop}
    {d : Nat} {e : Int64}
    (hrep : ∀ (t : MachineData) (σ σ' : RState) (v : α), LvInv σ → run t σ = .ok (v, σ') → LvAbove σ σ')
    (h : (lvC V need ok run res).Meets d e) :
    (lvC (llqT V) need (fun x t => ok (down x) t) run res).Meets d e := by
  refine h.refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨σ, img, ⟨vi0, q⟩, lo, lim⟩ := y
  obtain ⟨himg, ⟨hV, hlen, hI, -⟩, hls, hlo, hneed, hok⟩ := hargs
  obtain ⟨hsacc, ⟨hVacc, hW⟩, hstk⟩ := hacc
  refine ⟨⟨σ, img, vi0, lo, lim⟩, llqBase t.noMem.regs.r14.toBitVec ↦₆₄* q, ?_, ⟨himg, hV, hls, hlo, hneed, hok⟩,
    ⟨hsacc, hVacc, hstk⟩, ?_, fun _ h => h, fun _ _ h => h⟩
  · show (LCells (llqT V) _ _ img (vi0, q) lim ∗ _) ⊢ (LCells V _ _ img vi0 lim ∗ _) ∗ _
    exact Entails.of_eq (cells_llq (V := V) _ _ img (vi0, q) lim _)
  · intro s
    show (∃∗ σ' : RState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
        ⌜∃ v, run t.noMem σ = .ok (v, σ') ∧ res t.noMem σ σ' v s ∧
          LPost V t.noMem.regs.r14.toBitVec σ σ' img img' vi'⌝ ∗
        (LCells V t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img' vi' lim ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))) ∗
        (llqBase t.noMem.regs.r14.toBitVec ↦₆₄* q) ⊢
      ∃∗ σ' : RState, ∃∗ img' : StoreImg2, ∃∗ vi' : (llqT V).Img,
        ⌜∃ v, run t.noMem σ = .ok (v, σ') ∧ res t.noMem σ σ' v s ∧
          LPost (llqT V) t.noMem.regs.r14.toBitVec σ σ' img img' vi'⌝ ∗
        (LCells (llqT V) t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img' vi' lim ∗
          memRegion lo (t.noMem.regs.rsp.toBitVec.toNat - lo.toNat))
    simp only [sepExists_sepConj]
    refine sepExists_elim fun σ' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc, pure_sepConj]
    intro hh hp
    obtain ⟨⟨v, hrun, hres, hP⟩, hmem⟩ := hp
    have hab := hrep t.noMem σ σ' v (LvInv.of_lsRel himg.wf2.toWF hls) hrun
    refine ⟨σ', img', (vi', q), ?_⟩
    show (⌜_⌝ ∗ (LCells (llqT V) _ _ img' (vi', q) lim ∗ _)).holds hh
    rw [pure_sepConj]
    refine ⟨⟨v, hrun, hres, lpost_llq hP himg hls hlen hI hW hab⟩, ?_⟩
    exact (Entails.of_eq (cells_llq (V := V) _ _ img' (vi', q) lim _).symm) hh hmem

/-- **`lvl_simplify`'s contract at `llqT V`** from its contract at `V`. -/
theorem simpC_llq {V : Tables2} {d : Nat} {e : Int64} (h : (simpC V).Meets d e) : (simpC (llqT V)).Meets d e :=
  lvC_llq (fun _ σ σ' v hinv hrun => ((simplify_rep _ σ hinv) v σ' hrun).2.2.1) h

/-- The maker's cells at `llqT V` are its cells at `V` and the table's words. -/
theorem cells_mk {V : Tables2} (B S : BitVec 64) (img : StoreImg2) (p : (llqT V).Img) (E : SepProp) :
    (StoreCells2 B S img ∗ (llqT V).cells S p ∗ E) = (StoreCells2 B S img ∗ V.cells S p.1 ∗ E) ∗
      (llqBase S ↦₆₄* p.2) := by
  simp only [llqT]
  ac_rfl

open ConLecheX86.Model.Store ConLecheX86.Link in
/-- **A level maker's contract at `V` is its contract at `llqT V`**, when the model is a find-or-add of a level node
whose children are level nodes (`hm`). -/
theorem mkVC2_llq {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {d : Nat} {e : Int64}
    (hm : ∀ (st : Store) (img : StoreImg2) (t : MachineData) (r : Handle) (st' : Store), StoreImgOK2 st img →
      need st img t → model st t = some (r, st') → ∃ v : NodeL, st.intern2 (.l v) = some (r, st') ∧ st.KidsOK (.l v))
    (h : (mkVC2 V need model [2]).Meets d e) : (mkVC2 (llqT V) need model [2]).Meets d e := by
  refine h.refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨st, img, ⟨vi0, q⟩⟩ := y
  obtain ⟨himg, ⟨hV, hlen, hI, σ, hσ, hls⟩, hneed⟩ := hargs
  obtain ⟨hsacc, ⟨hVacc, hW⟩, heacc⟩ := hacc
  refine ⟨⟨st, img, vi0⟩, llqBase t.noMem.regs.r14.toBitVec ↦₆₄* q, ?_, ⟨himg, hV, hneed⟩, ⟨hsacc, hVacc, heacc⟩, ?_,
    fun _ h => h, fun _ _ h => h⟩
  · show (StoreCells2 _ _ img ∗ (llqT V).cells _ (vi0, q) ∗ _) ⊢ (StoreCells2 _ _ img ∗ V.cells _ vi0 ∗ _) ∗ _
    exact Entails.of_eq (cells_mk (V := V) _ _ img (vi0, q) _)
  · intro s
    show (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
        ⌜model st t.noMem = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
          V.acc t.noMem.regs.r14.toBitVec vi' ∧ Grow2 img img' ∧
          (∀ w ∈ [2], Fresh02 img img' s.regs.rax.toBitVec.toNat w) ∧
          (Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us)⌝ ∗
        (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img' ∗ V.cells t.noMem.regs.r14.toBitVec vi' ∗
          emp)) ∗ (llqBase t.noMem.regs.r14.toBitVec ↦₆₄* q) ⊢
      ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : (llqT V).Img,
        ⌜model st t.noMem = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ (llqT V).ok st' img' vi' ∧
          (llqT V).acc t.noMem.regs.r14.toBitVec vi' ∧ Grow2 img img' ∧
          (∀ w ∈ [2], Fresh02 img img' s.regs.rax.toBitVec.toNat w) ∧
          (Store.PadsOK2 st img.us → Store.PadsOK2 st' img'.us)⌝ ∗
        (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec img' ∗
          (llqT V).cells t.noMem.regs.r14.toBitVec vi' ∗ emp)
    simp only [sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc, pure_sepConj]
    intro hh hp
    obtain ⟨⟨hmod, himg', hV', hVacc', hg, hf, hpads⟩, hmem⟩ := hp
    subst hσ
    obtain ⟨v, hi, hk⟩ := hm _ img t.noMem _ st' himg hneed hmod
    have hx := (intern2_spec himg.wf hk hi).2.1
    have hl' : LsRel { σ with store := st' } img'.us :=
      LsRel.intern hls himg hk hi hg (hf 2 (List.mem_singleton_self 2))
    have hab : LvAbove σ { σ with store := st' } := ⟨hx.nodes, fun _ _ h => h⟩
    refine ⟨st', img', (vi', q), ?_⟩
    show (⌜_⌝ ∗ (StoreCells2 _ _ img' ∗ (llqT V).cells _ (vi', q) ∗ emp)).holds hh
    rw [pure_sepConj]
    refine ⟨⟨hmod, himg', ⟨hV', hlen, LlqI.up hI rfl himg.wf hls rfl himg'.wf hl' hab, { σ with store := st' }, rfl, hl'⟩,
      ⟨hVacc', hW⟩, hg, hf, hpads⟩, ?_⟩
    exact (Entails.of_eq (cells_mk (V := V) _ _ img' (vi', q) _).symm) hh hmem

/-- **`st_mk_lzero`'s contract at `llqT V`.** -/
theorem mkLZeroVC_llq {V : Tables2} {d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC V).Meets d e) :
    (ConLecheX86.F2.Prove.Lvl.Leq.mkLZeroVC (llqT V)).Meets d e :=
  mkVC2_llq (fun _ _ _ _ _ _ _ hmod => ⟨.zero, hmod, kidsOK_zero⟩) h

/-- **`st_mk_lsucc`'s contract at `llqT V`.** -/
theorem mkLSuccVC_llq {V : Tables2} {d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLSuccVC (llqT V)).Meets d e :=
  mkVC2_llq (fun _ _ _ _ _ _ hn hmod => ⟨_, hmod, kidsOK_succ hn⟩) h

/-- **`st_mk_lmax`'s contract at `llqT V`.** -/
theorem mkLMaxVC_llq {V : Tables2} {d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLMaxVC (llqT V)).Meets d e :=
  mkVC2_llq (fun _ _ _ _ _ _ hn hmod => ⟨_, hmod, kidsOK_max hn.1 hn.2⟩) h

/-- **`st_mk_limax`'s contract at `llqT V`.** -/
theorem mkLIMaxVC_llq {V : Tables2} {d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets d e) :
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC (llqT V)).Meets d e :=
  mkVC2_llq (fun _ _ _ _ _ _ hn hmod => ⟨_, hmod, kidsOK_imax hn.1 hn.2⟩) h

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.Lvl.SubstM in
theorem lvlSubstMC_llq {V : Tables2} {d : Nat} {e : Int64} (h : (lvlSubstMC V).Meets d e) :
    (lvlSubstMC (llqT V)).Meets d e := by
  refine h.refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨st, img, ⟨vi0, q⟩, L, lim, lo⟩ := y
  obtain ⟨⟨himg, ⟨hV, hlen, hI, σ, hσ, hls⟩, hL, hR, hu, hfit⟩, hone⟩ := hargs
  obtain ⟨hsacc, ⟨hVacc, hW⟩, hLacc, hstk⟩ := hacc
  refine ⟨⟨st, img, vi0, L, lim, lo⟩, llqBase t.noMem.regs.r14.toBitVec ↦₆₄* q, ?_, ⟨⟨himg, hV, hL, hR, hu, hfit⟩, hone⟩,
    ⟨hsacc, hVacc, hLacc, hstk⟩, ?_, fun _ h => h, fun _ _ h => h⟩
  · show (StoreCells2 _ _ img ∗ (llqT V).cells _ (vi0, q) ∗ _) ⊢ (StoreCells2 _ _ img ∗ V.cells _ vi0 ∗ _) ∗ _
    exact Entails.of_eq (cells_mk (V := V) _ _ img (vi0, q) _)
  · intro s
    simp only [lvlSubstMC, lvlSubstC, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc, pure_sepConj]
    intro hh hp
    obtain ⟨⟨hsub, himg', hV', hVacc', hstep⟩, hmem⟩ := hp
    subst hσ
    have hx : σ.store.Ext st' := (ConLecheX86.F2.Prove.F11.BelowKeep.Levels.substLW_ext hsub).ext himg.wf
    have hl' : LsRel { σ with store := st' } img'.us := LsRel.step hls himg hstep hx
    have hab : LvAbove σ { σ with store := st' } := ⟨hx.nodes, fun _ _ h => h⟩
    refine ⟨st', img', (vi', q), ?_⟩
    show (⌜_⌝ ∗ (StoreCells2 _ _ img' ∗ (llqT V).cells _ (vi', q) ∗ _)).holds hh
    rw [pure_sepConj]
    refine ⟨⟨hsub, himg', ⟨hV', hlen, LlqI.up hI rfl himg.wf hls rfl himg'.wf hl' hab, { σ with store := st' }, rfl, hl'⟩,
      ⟨hVacc', hW⟩, hstep⟩, ?_⟩
    exact (Entails.of_eq (cells_mk (V := V) _ _ img' (vi', q) _).symm) hh hmem

end ConLecheX86.Hand.Prove.Lvl.LlqLift
