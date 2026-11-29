-- IEEE 1076-2008 9.2.2: the operand of a unary logical operator is a
-- one-dimensional array of bit, boolean or std_ulogic
entity reduction_integer is
  port(n : in integer; b : out bit);
end;
architecture rtl of reduction_integer is
begin
  b <= and n;
end;
