-- IEEE 1076-2008 8.1: "prefix ::= name | function_call"; a qualified
-- expression is a primary, not a name, and cannot be the prefix of a
-- selected or indexed name. VESTs tc947, tc948.
entity qualified_expression_prefix is
  port(o : out bit);
end;
architecture rtl of qualified_expression_prefix is
  type r is record
    a : bit;
  end record;
begin
  o <= r'(a => '1').a; -- illegal: prefix is a qualified expression
end;
