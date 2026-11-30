-- IEEE 1076-2008 5.2.5: floating-point subtypes with a range
-- constraint, and a floating-point type definition
entity real_subtype1 is
  port(y : out boolean);
end;
architecture rtl of real_subtype1 is
  subtype unit_interval is real range 0.0 to 1.0;
  type voltage is range -5.0 to 5.0;
  subtype positive_voltage is voltage range 0.0 to voltage'high;
  constant half : unit_interval := 0.5;
  constant quarter : unit_interval := half / 2.0;
  constant vdd : voltage := 3.3;
  constant vcc : positive_voltage := vdd - 1.0;
  signal s : unit_interval := 0.25;
begin
  y <= s < half;
  p1: assert quarter = 0.25;
  p2: assert vcc > 2.0 and vcc < 2.5;
  p3: assert unit_interval'high = 1.0 and unit_interval'low = 0.0;
  p4: assert voltage'left = -5.0 and voltage'right = 5.0;
  p5: assert y;
end;
