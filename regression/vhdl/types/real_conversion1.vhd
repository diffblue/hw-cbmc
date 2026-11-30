-- IEEE 1076-2008 9.3.6: type conversions between the abstract numeric
-- types integer and real, which are closely related. A real is rounded
-- to the nearest integer; the LRM leaves the direction of a tie open,
-- and EBMC rounds away from zero.
entity real_conversion1 is
  port(i : in integer; r : in real; y : out integer);
end;
architecture rtl of real_conversion1 is
  constant three : integer := integer(2.5);
  constant minus_three : integer := integer(-2.5);
  constant two : integer := integer(2.4);
  constant pi : real := 3.14159;
  constant six : integer := integer(pi * 2.0);
  constant ten : real := real(10);
  constant n : natural := integer(ten / 2.0);
begin
  y <= integer(r);
  p1: assert three = 3 and minus_three = -3 and two = 2;
  p2: assert six = 6 and n = 5;
  p3: assert ten = 10.0 and real(3) = 3.0 and real(-1) = -1.0;
  p4: assert integer(real(i)) = i;
  p5: assert real(i) >= -2147483648.0 and real(i) <= 2147483647.0;
end;
