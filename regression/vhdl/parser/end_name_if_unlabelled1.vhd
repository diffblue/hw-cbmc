-- IEEE 1076-2008 10.8: a label after "end if" requires the if statement
-- to have that label
entity end_name_if_unlabelled1 is port(a : in bit; o : out bit); end;
architecture rtl of end_name_if_unlabelled1 is
begin
  process(a)
  begin
    if a = '1' then
      o <= '1';
    end if l1;
  end process;
end;
