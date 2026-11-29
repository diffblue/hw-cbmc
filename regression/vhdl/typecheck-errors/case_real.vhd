-- IEEE 1076-2008 10.9: the selector of a case statement is of a
-- discrete type or a one-dimensional character array type; real is
-- neither
entity case_real is
  port(r : in real; y : out bit);
end;
architecture rtl of case_real is
begin
  process(r)
  begin
    case r is
      when 0.0 => y <= '0';
      when others => y <= '1';
    end case;
  end process;
end;
