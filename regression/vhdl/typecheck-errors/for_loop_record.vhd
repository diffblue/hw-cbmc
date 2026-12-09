-- IEEE 1076-2008 10.10: the range of a for loop is a discrete range;
-- a record type is not discrete
entity for_loop_record is
end;
architecture rtl of for_loop_record is
  type rec is record
    a : bit;
  end record;
begin
  process
  begin
    for r in rec loop
    end loop;
  end process;
end;
