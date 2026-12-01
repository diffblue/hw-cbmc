-- IEEE 1076-2008 9.1: expression ::= ... | relation [ nand relation ];
-- nand cannot be chained without parentheses
entity nand_chain1 is port(a, b, c : in bit; o : out bit); end;
architecture rtl of nand_chain1 is
begin
  o <= a nand b nand c;
end;
