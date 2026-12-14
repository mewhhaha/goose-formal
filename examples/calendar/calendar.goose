// Monday is 1 and Sunday is 7. Other numbers are invalid.
export fn weekday(day: u8) -> bool {
    return day >= 1 && day <= 5;
}

export fn working_day(is_weekday: bool, is_holiday: bool) -> bool {
    return is_weekday && !is_holiday;
}
