-- IEEE 1076-2008 9.2.2, 9.3.2: the type of a string literal is given by
-- the context; the operand of a unary logical operator has no context,
-- so the literal must be qualified, e.g. xor bit_vector'("1010")
entity reduction_literal is
  port(b : out bit);
end;
architecture rtl of reduction_literal is
begin
  b <= xor "1010";
end;
