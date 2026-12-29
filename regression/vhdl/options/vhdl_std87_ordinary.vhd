-- IEEE 1076-1987 13.10: the replacement characters are optional; the
-- quotation mark, | and # keep working with --1076-1987
entity vhdl_std87_ordinary is
  port(sel : in integer range 0 to 3);
end;
architecture rtl of vhdl_std87_ordinary is
  constant fourteen : integer := 16#E#;
  constant greeting : string(1 to 5) := "hello";
  constant byte : bit_vector(7 downto 0) := X"F0";
  signal low : bit;
begin
  process(sel)
  begin
    case sel is
      when 0 | 1 => low <= '1';
      when 2 | 3 => low <= '0';
    end case;
  end process;

  p1: assert fourteen = 14;
  p2: assert greeting = "hello";
  p3: assert byte = "11110000";
  p4: assert (sel = 0 or sel = 1) = (low = '1');
end;
