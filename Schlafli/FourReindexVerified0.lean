import Schlafli.FourReindexPart0N0
import Schlafli.FourReindexPart0N1
import Schlafli.FourReindexPart0N2
import Schlafli.FourReindexPart0N3
import Schlafli.FourReindexPart0N4
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem assemble {A : Type u} (l : List A) (test : A → Bool) (parts : List (List A))
    (hl : parts.flatten = l) (hg : ∀ part ∈ parts, part.all test = true) :
    l.all test = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rw [← hl] at hx
  obtain ⟨part,hp,hx⟩ := List.mem_flatten.mp hx
  exact List.all_eq_true.mp (hg part hp) x hx

theorem all_0 : p.all (rowCheck 0) = true := by
  apply assemble p (rowCheck 0) [((p.drop 0).take 2), ((p.drop 2).take 2), ((p.drop 4).take 2), ((p.drop 6).take 2), ((p.drop 8).take 2), ((p.drop 10).take 2), ((p.drop 12).take 2), ((p.drop 14).take 2), ((p.drop 16).take 2), ((p.drop 18).take 2), ((p.drop 20).take 2), ((p.drop 22).take 2), ((p.drop 24).take 2), ((p.drop 26).take 2), ((p.drop 28).take 2), ((p.drop 30).take 2), ((p.drop 32).take 2)] (by decide)
  intro part hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chunk_0_0
  · exact chunk_0_2
  · exact chunk_0_4
  · exact chunk_0_6
  · exact chunk_0_8
  · exact chunk_0_10
  · exact chunk_0_12
  · exact chunk_0_14
  · exact chunk_0_16
  · exact chunk_0_18
  · exact chunk_0_20
  · exact chunk_0_22
  · exact chunk_0_24
  · exact chunk_0_26
  · exact chunk_0_28
  · exact chunk_0_30
  · exact chunk_0_32

end Schlafli.Characteristic.Reindex