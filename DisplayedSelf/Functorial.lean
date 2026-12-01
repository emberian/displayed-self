import DisplayedSelf.Functorial.Desc
import DisplayedSelf.Functorial.Dilemma

namespace DisplayedSelf.Functorial

def summary : List (String × String) :=
  [ ( "Functorial.Desc.displayed_section_equiv_induction"
    , "Dependent elimination (with large elimination into Type v) on an F-algebra is constructively equivalent to sections for every displayed algebra over F." )
  , ( "Functorial.Desc.mu_has_displayed_sections"
    , "Initial algebras Mu D : Type 0 of strictly positive descriptions D : Desc admit unique displayed sections into any universe level." )
  , ( "Functorial.Desc.dupMu_diag"
    , "Every D : Desc admits a contraction-free catamorphic diagonal dupMu D : Mu D → Mu D × Mu D satisfying dupMu D x = (x, x)." )
  , ( "Functorial.Dilemma.finTrie_iso"
    , "For finite non-recursive domains A : FinDom, evalFinDom A → Mu D is constructively isomorphic to Mu (trieDesc A D)." )
  , ( "Functorial.Dilemma.no_iso_poly_adt_to_nat_bool"
    , "Every finitary polynomial ADT Mu P.toDesc injects constructively into Nat; by Cantor diagonalization, none is isomorphic to Nat → Bool." )
  , ( "Functorial.Dilemma.no_oneQuery_dup"
    , "No single-evaluation (1-query linear) consumer of f : Nat → Bool can duplicate f ↦ (f, f)." )
  , ( "Functorial.Dilemma.no_peano_in_finDom"
    , "By constructive pigeonhole, no finite trie-decomposable domain evalFinDom A can carry a Peano (zero, succ) structure." )
  ]

end DisplayedSelf.Functorial
