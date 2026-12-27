-- IEEE 1076-2008 9.3.3.1: positional associations must precede named
-- ones; the error is reported at the positional element
entity aggregate_positional_after_named is
  port(y : out bit_vector(0 to 1));
end;
architecture rtl of aggregate_positional_after_named is
begin
  y <= (1 => '0', '1');
end;
