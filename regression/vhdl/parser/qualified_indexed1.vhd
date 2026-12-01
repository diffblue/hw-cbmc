-- IEEE 1076-2008 8.1: prefix ::= name | function_call; a qualified
-- expression is a primary (9.3.5) and cannot be indexed
entity qualified_indexed1 is port(o : out bit); end;
architecture rtl of qualified_indexed1 is
begin
  o <= bit_vector'("10")(0);
end;
