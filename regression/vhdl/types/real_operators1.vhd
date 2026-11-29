-- IEEE 1076-2008 9.2.3, 9.2.6, 9.2.7, 9.2.8: the predefined operators
-- on real: the relational operators, + - * /, unary - and abs, and
-- real ** integer, which permits a negative exponent
entity real_operators1 is
  port(r : in real; y : out boolean);
end;
architecture rtl of real_operators1 is
  constant two : real := 1.0 + 1.0;
  constant eight : real := two ** 3;
  constant quarter : real := two ** (-2);
  constant minus_half : real := -(1.0 / two);
  constant half : real := abs minus_half;
begin
  y <= r >= 0.0;
  p1: assert eight = 8.0 and quarter = 0.25;
  p2: assert half = 0.5 and minus_half < 0.0;
  p3: assert 1.5 ** 2 = 2.25 and 10.0 ** 0 = 1.0;
  p4: assert two * two - two = two and two / two = 1.0;
  p5: assert 1.0 < 2.0 and 2.0 <= 2.0 and 2.0 > 1.0 and 2.0 >= 2.0;
  p6: assert 1.0 /= 2.0 and not (1.0 = 2.0);
  p7: assert 0.1 + 0.2 /= 0.3; -- IEEE 754 double precision
  p8: assert (r > 1.0) = (r - 1.0 > 0.0);
end;
