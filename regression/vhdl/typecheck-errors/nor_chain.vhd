-- IEEE 1076-2008 9.1: "expression ::= ... | relation [ nand relation ]
-- | relation [ nor relation ] | ..."; unlike and/or/xor/xnor, nand and
-- nor cannot be chained without parentheses (likewise 1076-1993 7.1).
-- VESTs tc1796.
entity nor_chain is
  port(a, b, c : in bit; o : out bit);
end;
architecture rtl of nor_chain is
begin
  o <= a nor b nor c; -- illegal: nor cannot be chained
end;
