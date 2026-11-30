-- IEEE 1076-2008 5.2.5: the floating-point type real, with real
-- literals and arithmetic; used by the VESTs and Ashenden testbenches
-- for delays and in constant expressions
entity real1 is
  port(y : out bit);
end;
architecture rtl of real1 is
  constant pi : real := 3.14159;
  constant twice : real := pi * 2.0;
  constant n : integer := integer(twice);
begin
  y <= '1' when twice > 6.0 else '0';
  p1: assert twice > 6.0 and twice < 6.5;
  p2: assert n = 6;
  p3: assert y = '1';
end;
