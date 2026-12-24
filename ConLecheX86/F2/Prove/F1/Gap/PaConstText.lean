import ConLecheX86.F2.Prove.F1.Gap.PaConst
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc any_absorb any_frame drop3 Kept.trans')
open ConLecheX86.Prove.F1.ListBuf
open ConLecheX86.Prove.F1.PaConst (regs ids64 hsOf hsOf_succ buf bufOut bufAcc grant_call regs_const wpS_rd wpS_wr rd32_at toNat_sw32 toNat_sw32')
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PaConst

theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_const := by rfl

variable [XHost]

/-- **`pa_const` meets its contract**: the text placed anywhere in any host program, when the code at `st_mk_llist` meets `mkLListVC V hs` for every list of handles, the code at
`st_mk_const` meets `mkConstVC V` (both with a reservation `dg`), `pa_gap` meets `gapC`, and every image of the store's other tables keeps the names' declaration words (`hD`). -/
theorem pa_const_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_const k) (V : Tables2) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) {dg : Nat}
    (hdg : dg + 48 < 2 ^ 64) (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dg (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dg (Kraken.Labels.label! "st_mk_const"))
    (hgap : ConLecheX86.F2.Prove.F1.IdTail.gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) : (paConstG V).Meets (dg + 48) (Kraken.Labels.label! "pa_const") := by
  rw [← code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨n, us, hx⟩ := regs_const hrg
  have hbuf : buf x.r t.noMem = (t.regs.rdx.toBitVec ↦₆₄* ids64 us) := by rw [hx]; rfl
  simp only [paConstG, applyBG, hbuf] at hmem
  have hacc' : (paConstG V).acc x t := by
    obtain ⟨a1, a2, a3, a5, a4⟩ := hacc
    refine ⟨a1, a2, a3, a5, ?_⟩
    rw [hx] at a4 ⊢
    exact a4
  exact (cuts V dg x n us R ra t).runs_label
    (fun | .entry => r_entry hk V dg hdg x hx R ra t
         | .loop i k0 => r_loop hk V dg x R ra t i k0
         | .mask i k0 => r_mask hk V dg x R ra t i k0
         | .done k0 => r_done hk V hD dg hll hmc hgap x hx R ra t k0)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc', hstk, hal⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.PaConst
