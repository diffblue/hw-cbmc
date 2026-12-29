-- IEEE 1076-1987 13.10 (IEEE 1076-2008 15.10), allowable replacements
-- of characters: % for the quotation marks of a string literal or bit
-- string literal (a % inside is written %%), : for both # of a based
-- literal, and ! for | between choices. Accepted with --1076-1987.
entity replacement_characters87 is
  port(sel : in integer range 0 to 3);
end;
architecture rtl of replacement_characters87 is
  -- : as the declaration separator and as the based literal delimiter
  constant fourteen : integer := 16:E:;
  constant ten : integer := 2:1010:;
  constant greeting : string(1 to 5) := %hello%;
  -- %% stands for one %
  constant percent : string(1 to 4) := %50%%!%;
  constant byte : bit_vector(7 downto 0) := X%F0%;
  constant nibble : bit_vector(3 downto 0) := B%1010%;
  signal low : bit;
begin
  process(sel)
  begin
    case sel is
      when 0 ! 1 => low <= '1';
      when 2 ! 3 => low <= '0';
    end case;
  end process;

  p1: assert fourteen = 14;
  p2: assert ten = 10;
  p3: assert greeting = "hello";
  p4: assert percent = "50%!";
  p5: assert percent(3) = '%';
  p6: assert byte = "11110000";
  p7: assert nibble = "1010";
  p8: assert (sel = 0 or sel = 1) = (low = '1');
end;
