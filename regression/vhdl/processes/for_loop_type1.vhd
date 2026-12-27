-- IEEE 1076-2008 10.10: the discrete range of a for loop may be a
-- discrete subtype indication, e.g. a type name such as boolean or an
-- enumeration type
entity for_loop_type1 is
  port(y : out bit_vector(0 to 2));
end;
architecture rtl of for_loop_type1 is
  type color is (red, green, blue);
begin
  process
    variable count : integer := 0;
    variable v : bit_vector(0 to 2) := "000";
  begin
    for b in boolean loop
      count := count + 1;
    end loop;
    for c in color loop
      v(color'pos(c)) := '1';
    end loop;
    y <= v;
    wait;
  end process;
  p1: assert y = "111";
end;
