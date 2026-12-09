-- IEEE 1076-2008 15.5.2: a decimal literal is a real literal if and
-- only if it has a point; 1E3 is the integer literal 1000, and the
-- exponent of a real literal may be negative
entity real_literal1 is
  port(y : out boolean);
end;
architecture rtl of real_literal1 is
  constant k : integer := 1E3;
  constant m : integer := 1_0e+2;
  constant r : real := 1.5e-3;
  constant big : real := 6.02E+23;
  constant with_underscores : real := 1_000.000_1;
begin
  y <= k = 1000;
  p1: assert k = 1000 and m = 1000;
  p2: assert r = 0.0015 and r * 1000.0 = 1.5;
  p3: assert big > 6.0E23 and big < 6.1E23;
  p4: assert with_underscores = 1000.0001;
  p5: assert y;
end;
