-- IEEE 1076-2008 9.1: "simple_expression ::= [ sign ] term { adding_operator
-- term }"; a sign may only precede the first term, so "a + -b" and
-- "a / -b" require parentheses. VESTs tc1802, tc2188.
entity sign_after_operator is
  port(a, b : in integer; o : out integer);
end;
architecture rtl of sign_after_operator is
begin
  o <= a + -b; -- illegal: sign after a binary operator
end;
