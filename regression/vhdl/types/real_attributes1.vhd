-- IEEE 1076-2008 16.2.2: the attributes 'left, 'right, 'high and 'low
-- of real and of a floating-point subtype; 5.2.5.2: the range of real
-- includes -1.0E308 to 1.0E308
entity real_attributes1 is
  port(y : out boolean);
end;
architecture rtl of real_attributes1 is
  subtype unit_interval is real range 0.0 to 1.0;
  subtype reversed is real range 1.0 downto 0.0;
  constant big : real := 1.0E308;
begin
  y <= real'high > big;
  p1: assert real'high >= 1.0E308 and real'low <= -1.0E308;
  p2: assert real'left = real'low and real'right = real'high;
  p3: assert unit_interval'left = 0.0 and unit_interval'right = 1.0;
  p4: assert reversed'left = 1.0 and reversed'low = 0.0;
  p5: assert y;
end;
