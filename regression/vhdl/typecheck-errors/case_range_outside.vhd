-- IEEE 1076-2008 10.9: a choice must belong to the subtype of the
-- selector; the error is reported at the bound of the choice
entity case_range_outside is
  port(a : in integer range 20 to 45; y : out bit);
end;
architecture rtl of case_range_outside is
begin
  process(a)
  begin
    case a is
      when 0 to 100 => y <= '0';
    end case;
  end process;
end;
